#!/usr/bin/env python3
"""Trusted Actions runner and shared Git operations. Uses only Git, Python and OpenSSL."""
from __future__ import annotations

import base64
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
import unicodedata
from pathlib import Path
from urllib.parse import quote

SOURCE = {".tex", ".bib", ".sty", ".cls", ".bst"}
READABLE = SOURCE | {".ltx", ".bbl", ".dtx", ".md", ".txt", ".tikz", ".csv"}
PROTECTED = {"agents.md", "claims.md", "paper_context.md", "codeowners", "skill.md"}
OID = re.compile(r"[0-9a-f]{40}")
DIGEST = re.compile(r"[0-9a-f]{64}")
PROJECT = re.compile(r"[0-9a-f]{24}")
SIGNOFF = re.compile(r"Overleaf-Approved: ([0-9a-f]{40}) ([0-9a-f]{64})")
MAX_TEXT = 32 * 1024 * 1024
HERE = Path(__file__).resolve().parent


class Stop(Exception):
    """A safe, actionable reason to stop. Never include a URL, credential or raw stderr."""


def require(ok, message):
    if not ok:
        raise Stop(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def canonical(obj):
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode()


def classify(data):
    msg = data.lower()
    for patterns, tag in [
        ((b"401", b"authentication failed", b"could not read password"), "AUTH_401"),
        ((b"403", b"forbidden", b"permission denied"), "ACCESS_403"),
        ((b"404", b"repository not found", b"project not found"), "NOT_FOUND_404"),
        ((b"429", b"too many requests", b"rate limit"), "RATE_LIMIT"),
        ((b"non-fast-forward", b"fetch first", b"stale info", b"cannot lock ref",
          b"failed to update ref"), "REF_MOVED"),
        ((b"could not resolve", b"timed out", b"connection reset", b"connection refused",
          b"network is unreachable", b"http 502", b"http 503"), "NETWORK"),
    ]:
        if any(p in msg for p in patterns):
            return tag
    return "COMMAND_FAILED"


def run(cmd, *, cwd=None, data=b"", extra=None, timeout=120, label="COMMAND"):
    # Do not pass Actions control variables, trace options or unrelated credentials to Git.
    env = {k: os.environ[k] for k in ("PATH", "HOME", "TMPDIR", "SystemRoot") if k in os.environ}
    env.update(LC_ALL="C", GIT_TERMINAL_PROMPT="0", GIT_CONFIG_NOSYSTEM="1",
               GIT_CONFIG_GLOBAL=os.devnull, GIT_NO_REPLACE_OBJECTS="1", GH_PROMPT_DISABLED="1")
    env.update(extra or {})
    try:
        p = subprocess.run(cmd, cwd=cwd, env=env, input=data, stdout=subprocess.PIPE,
                           stderr=subprocess.PIPE, timeout=timeout)
    except subprocess.TimeoutExpired:
        raise Stop(label + "_TIMEOUT") from None
    except OSError:
        raise Stop(label + "_UNAVAILABLE") from None
    if p.returncode:
        raise Stop(label + "_" + classify(p.stderr + p.stdout))
    return p.stdout


def git(repo, *args, **kw):
    return run(["git", "-c", "core.hooksPath=/dev/null", "-c", "credential.helper=",
                "-c", "http.followRedirects=false", "-c", "protocol.ext.allow=never",
                "-C", str(repo), *args], label="GIT", **kw)


def oid(v):
    val = v.decode("ascii").strip() if isinstance(v, bytes) else v
    require(isinstance(val, str) and OID.fullmatch(val) and int(val, 16), "INVALID_REVISION")
    return val


def path_ok(path):
    return (isinstance(path, str) and 0 < len(path) <= 2048 and "\\" not in path
            and ":" not in path and all(c.isprintable() for c in path)
            and unicodedata.normalize("NFC", path) == path
            and all(part and not part.startswith(".") and not part.endswith((" ", "."))
                    and part.casefold() not in PROTECTED for part in path.split("/")))


def branch_ok(branch):
    return (isinstance(branch, str) and re.fullmatch(r"[A-Za-z0-9_][A-Za-z0-9._/-]*", branch)
            and ".." not in branch and not branch.endswith(("/", ".", ".lock"))
            and all(p and not p.startswith(".") and not p.endswith(".lock")
                    for p in branch.split("/")))


def inventory(repo, rev, root=""):
    """Return {relative paper path: [mode, OID, size]} without checking out untrusted data."""
    require(not root or path_ok(root), "UNSAFE_ROOT")
    prefix = root + "/" if root else ""
    entries, seen = {}, set()
    raw = git(repo, "ls-tree", "--full-tree", "-rlz", oid(rev))
    for record in raw.split(b"\0"):
        if not record:
            continue
        desc, rawpath = record.split(b"\t", 1)
        name = rawpath.decode("utf-8")
        if not name.startswith(prefix):
            continue
        path = name[len(prefix):]
        if any(part.startswith(".") or part.casefold() in PROTECTED for part in path.split("/")):
            continue
        require(path_ok(path) and path.casefold() not in seen, "UNSAFE_OR_COLLIDING_PATH")
        seen.add(path.casefold())
        mode, kind, blob, size = desc.decode().split()
        require(kind == "blob" and mode in ("100644", "100755"), "LINK_OR_SUBMODULE")
        entries[path] = [mode, oid(blob), int(size)]
    return entries


def read_blob(repo, entry):
    require(entry[2] <= MAX_TEXT, "OVERSIZE_TEXT")
    data = git(repo, "cat-file", "blob", oid(entry[1]))
    require(len(data) == entry[2], "BAD_BLOB")
    return data


def delta(repo, base, head, root):
    """Include only changed source files. Never infer rename, deletion or mode intent."""
    old, new = inventory(repo, base, root), inventory(repo, head, root)
    out = {}
    for name in sorted(old.keys() | new.keys()):
        a, b = old.get(name), new.get(name)
        if a == b:
            continue
        require(Path(name).suffix.lower() in SOURCE, "REVIEW_NON_SOURCE_CHANGE")
        require(b is not None, "DELETE_OR_RENAME_BLOCKED")
        require(b[0] == (a[0] if a else "100644"), "MODE_CHANGE_BLOCKED")
        require(b[2] and (not a or b[2] * 4 >= a[2]), "EMPTY_OR_TRUNCATED_SOURCE")
        out[name] = [a, b]
    require(out, "NO_SOURCE_DELTA")
    # A marker must never authorize a commit that also changes workflow or policy files.
    prefix = root + "/" if root else ""
    all_paths = git(repo, "diff", "--name-only", "--no-renames", "--no-ext-diff",
                    "--no-textconv", "-z", oid(base), oid(head), "--").split(b"\0")
    require({p.decode() for p in all_paths if p} == {prefix + p for p in out},
            "MIXED_OR_PROTECTED_COMMIT")
    return out


def approval(cfg, base, revision, changes):
    body = ["overleaf-sync/v1", cfg["repository"].lower(), cfg["project_sha256"],
            cfg["root"], cfg["branch"], oid(base), oid(revision), changes]
    return "Overleaf-Approved: " + revision + " " + sha(canonical(body))


def editable(data):
    require(b"\0" not in data and not data.startswith(b"version https://git-lfs.github.com/spec/"),
            "BINARY_OR_LFS")
    try:
        data.decode("utf-8")
    except UnicodeDecodeError:
        raise Stop("NON_UTF8_SOURCE") from None
    require(not re.search(rb"(?m)^(?:<{7}|>{7}|\|{7})(?:\s|$)", data), "CONFLICT_MARKERS")
    return data


def merge(base, intended, latest):
    """None means absent. A file removed remotely is never recreated as a modification."""
    editable(intended)
    require(intended.strip(), "EMPTY_OR_TRUNCATED_SOURCE")
    if base is None:
        require(latest is None or latest == intended, "INDEPENDENT_ADDITIONS")
        return intended
    require(latest is not None, "REMOTE_DELETION")
    editable(base)
    editable(latest)
    if latest == intended or latest == base:
        return intended
    with tempfile.TemporaryDirectory() as tmp:
        for n, data in (("latest", latest), ("base", base), ("accepted", intended)):
            (Path(tmp) / n).write_bytes(data)
        try:
            result = git(tmp, "merge-file", "-p", "--diff3", "latest", "base", "accepted")
        except Stop:
            raise Stop("MERGE_CONFLICT") from None
        require(result.strip() and len(result) * 4 >= len(latest), "TRUNCATED_MERGE")
        return editable(result)


class Remote:
    """One fixed origin. The production entry point only constructs an Overleaf HTTPS URL."""

    def __init__(self, directory, url, auth):
        self.repo = Path(directory) / "remote.git"
        git(directory, "init", "--bare", "--quiet", str(self.repo))
        self.url = url
        self.auth = auth
        self.branch = None

    def head(self):
        raw = git(self.repo, "ls-remote", "--symref", "--exit-code", self.url, "HEAD",
                  extra=self.auth).decode()
        match = re.search(r"^ref: refs/heads/([^\t\n]+)\tHEAD$", raw, re.M)
        tip = re.search(r"^([a-f0-9]{40})\tHEAD$", raw, re.M)
        require(match and tip and branch_ok(match[1]), "MISSING_OR_UNSAFE_REMOTE_HEAD")
        require(self.branch in (None, match[1]), "REMOTE_BRANCH_CHANGED")
        self.branch = match[1]
        return oid(tip[1])

    def fetch(self):
        if self.branch is None:
            self.head()
        git(self.repo, "fetch", "--no-tags", "--quiet", self.url,
            "refs/heads/" + self.branch, extra=self.auth)
        return oid(git(self.repo, "rev-parse", "--verify", "FETCH_HEAD"))

    def push(self, commit):
        git(self.repo, "push", "--porcelain", self.url,
            oid(commit) + ":refs/heads/" + self.branch, extra=self.auth)


def require_ancestor(repo, old, new):
    try:
        git(repo, "merge-base", "--is-ancestor", oid(old), oid(new))
    except Stop:
        raise Stop("MISSING_OR_DIVERGENT_HISTORY") from None


def plan_tree(gh, remote, latest, changes, baseline):
    """Stage an entire candidate in a disposable bare index. No worktree filters or staging of extras."""
    repo = remote.repo
    current = inventory(repo, latest)
    git(repo, "read-tree", latest)
    result = {}
    for name, (a, b) in changes.items():
        require(baseline.get(name) == a, "BASELINE_DIVERGED")
        c = current.get(name)
        if c:
            require(c[0] == b[0], "REMOTE_MODE_MISMATCH")
        merged = merge(read_blob(gh, a) if a else None, read_blob(gh, b),
                       read_blob(repo, c) if c else None)
        blob = oid(git(repo, "hash-object", "-w", "--stdin", data=merged))
        if c is None:
            require(not any(p.casefold() == name.casefold()
                            or p.casefold().startswith(name.casefold() + "/")
                            or name.casefold().startswith(p.casefold() + "/") for p in current),
                    "REMOTE_PATH_COLLISION")
        git(repo, "update-index", "--add", "--cacheinfo", b[0], blob, name)
        result[name] = blob
    return oid(git(repo, "write-tree")), result


def tree(repo, rev):
    return oid(git(repo, "rev-parse", oid(rev) + "^{tree}"))


def synchronize(gh, remote, cfg, base, head, receipt, check_tip):
    """Use a verified common base. Recompute once after a confirmed remote advance."""
    check_tip()
    sign = SIGNOFF.fullmatch(receipt)
    require(sign and oid(sign[1]), "MISSING_APPROVAL")
    require(oid(git(gh, "rev-parse", oid(head) + "^1")) == oid(base), "STALE_GITHUB_PARENT")
    changes = delta(gh, base, head, cfg["root"])
    require(approval(cfg, base, sign[1], changes) == receipt, "APPROVAL_MISMATCH")
    latest = remote.fetch()
    require_ancestor(remote.repo, sign[1], latest)
    baseline = inventory(remote.repo, sign[1])
    for attempt in range(2):
        candidate, files = plan_tree(gh, remote, latest, changes, baseline)
        same = tree(remote.repo, latest) == candidate
        failure = None
        check_tip()
        if remote.head() != latest:
            failure = "GIT_REF_MOVED"
        elif not same:
            ident = {"GIT_" + role + "_" + key: value for role in ("AUTHOR", "COMMITTER")
                     for key, value in (("NAME", "paper-sync-bot"),
                                        ("EMAIL", "paper-sync-bot@users.noreply.github.com"))}
            commit = oid(git(remote.repo, "commit-tree", candidate, "-p", latest,
                             "-m", "Apply approved paper revision " + head, extra=ident))
            try:
                remote.push(commit)
            except Stop as exc:
                failure = str(exc)
        # Read back objects over a new Git transaction even on no-op or lost acknowledgement.
        actual = remote.fetch()
        if tree(remote.repo, actual) == candidate:
            require(remote.head() == actual, "REMOTE_MOVED_AFTER_WRITE")
            check_tip()
            return actual, {"before": base, "approved": receipt, "parent": latest,
                            "expected_tree": candidate, "files": files,
                            "status": "already-present" if same else "verified"}
        if failure != "GIT_REF_MOVED" or latest == actual:
            raise Stop(failure or "POST_PUSH_MISMATCH")
        require_ancestor(remote.repo, latest, actual)
        latest = actual
    raise Stop("REPEATED_REMOTE_MOVEMENT")


def capture(gh, remote, cfg, gh_rev, ol_rev, run_id, attempt, proof=None):
    files = inventory(remote.repo, ol_rev)
    body = {"version": 1, "binding": cfg, "github": oid(gh_rev), "overleaf": oid(ol_rev),
            "remote_branch": remote.branch, "run": str(run_id), "attempt": str(attempt),
            "github_files": inventory(gh, gh_rev, cfg["root"]), "overleaf_files": files,
            "overleaf_tree": tree(remote.repo, ol_rev), "proof": proof, "text": {}}
    text_size = 0
    for path, entry in files.items():
        if Path(path).suffix.lower() in READABLE:
            text_size += entry[2]
            require(text_size <= MAX_TEXT, "OVERSIZE_SNAPSHOT")
            data = read_blob(remote.repo, entry)
            body["text"][path] = base64.b64encode(data).decode("ascii")
    return body


def seal(payload, cert):
    require(sha(cert.read_bytes()) == payload["binding"]["reader_sha256"], "READER_MISMATCH")
    return run(["openssl", "cms", "-encrypt", "-binary", "-aes-256-gcm", "-outform", "DER",
                "-recip", str(cert), "-keyopt", "rsa_padding_mode:oaep",
                "-keyopt", "rsa_oaep_md:sha256"], data=canonical(payload), label="ENCRYPT")


def cloud_remote(directory, cfg, env):
    project = env.get("OVERLEAF_PROJECT_ID", "").strip().lower()
    token = env.get("OL_TOKEN", "")
    require(PROJECT.fullmatch(project), "MISSING_OR_INVALID_PROJECT_ID")
    require(sha(project.encode()) == cfg["project_sha256"], "PROJECT_ID_MISMATCH")
    require(token and not any(c in token for c in "\r\n\0"), "MISSING_OVERLEAF_SECRET")
    helper = Path(directory) / "askpass"
    helper.write_text("""#!/bin/sh
case "$1" in
    "Password for 'https://git@git.overleaf.com'"*|"Password for 'https://git@git.overleaf.com/"*)
        printf '%s\\n' "$OL_TOKEN" ;;
    *) exit 1 ;;
esac
""")
    helper.chmod(0o700)
    return Remote(directory, "https://git@git.overleaf.com/" + project,
                  {"GIT_ASKPASS": str(helper), "OL_TOKEN": token})


def check_github_tip(cfg, head):
    branch = quote(cfg["branch"], safe="/")
    ref = "repos/" + cfg["repository"] + "/git/ref/heads/" + branch
    tip = run(["gh", "api", "--hostname", "github.com", ref, "--jq", ".object.sha"],
              extra={"GH_TOKEN": os.environ["GH_TOKEN"]}, label="GITHUB")
    require(oid(tip) == head, "STALE_GITHUB_HEAD")


def sync_inputs(event, env, head):
    if env["GITHUB_EVENT_NAME"] == "push":
        require(not event.get("forced") and not event.get("created") and not event.get("deleted"),
                "UNSAFE_PUSH_EVENT")
        require(event["after"] == head, "WRONG_PUSH_HEAD")
        base = oid(event["before"])
        lines = event["head_commit"]["message"].splitlines()
        require(lines and not lines[0].startswith("[overleaf-sync]"), "LOOP_GUARD")
        receipts = [line for line in lines if line.startswith("Overleaf-Approved:")]
        require(len(receipts) == 1, "MISSING_OR_MULTIPLE_APPROVALS")
        return base, receipts[0]
    require(env["GITHUB_EVENT_NAME"] == "workflow_dispatch", "INVALID_EVENT")
    inputs = event["inputs"]
    require(oid(inputs["after"]) == head, "STALE_DISPATCH")
    return oid(inputs["before"]), inputs["approval"]


def main(mode):
    os.umask(0o077)
    env = os.environ
    cfg = json.loads((HERE / "bridge.json").read_text())
    gh = Path(env["GITHUB_WORKSPACE"])
    head = oid(env["GITHUB_SHA"])
    branch = cfg["branch"]
    event = json.loads(Path(env["GITHUB_EVENT_PATH"]).read_bytes())
    require(mode in ("test", "compare", "sync") and cfg["version"] == 1, "BAD_MODE")
    require(env["GITHUB_REPOSITORY"].lower() == cfg["repository"].lower()
            and env["GITHUB_REF"] == "refs/heads/" + branch
            and env["GITHUB_EVENT_NAME"] in ("workflow_dispatch", "push")
            and event["repository"]["default_branch"] == branch and branch_ok(branch)
            and oid(git(gh, "rev-parse", "HEAD")) == head, "UNTRUSTED_REF_OR_REPOSITORY")
    check = lambda: check_github_tip(cfg, head)
    check()
    with tempfile.TemporaryDirectory(dir=env["RUNNER_TEMP"]) as tmp:
        remote = cloud_remote(tmp, cfg, env)
        if mode == "test":
            remote.head()
            print("Overleaf read authentication passed (ls-remote). No write was attempted.")
            return
        proof = None
        if mode == "compare":
            revision = remote.fetch()
        else:
            require("sync" in cfg["roles"], "WRITER_DISABLED")
            base, receipt = sync_inputs(event, env, head)
            message = git(gh, "show", "-s", "--format=%B", head)
            require(not message.startswith(b"[overleaf-sync]"), "LOOP_GUARD")
            revision, proof = synchronize(gh, remote, cfg, base, head, receipt, check)
        payload = capture(gh, remote, cfg, head, revision, env["GITHUB_RUN_ID"],
                          env["GITHUB_RUN_ATTEMPT"], proof)
        encrypted = seal(payload, HERE / "reader.pem")
        check()
        require(remote.head() == revision, "REMOTE_MOVED_DURING_CAPTURE")
        with (Path(env["RUNNER_TEMP"]) / "snapshot.cms").open("xb") as f:
            f.write(encrypted)
        print("Encrypted " + ("verified readback" if proof else "read-only comparison") +
              " for GitHub " + head + ". Inspect the matching artifact.")


if __name__ == "__main__":
    try:
        main(sys.argv[1])
    except Stop as err:
        sys.exit("Overleaf bridge: " + str(err))
    except Exception as err:
        sys.exit("Overleaf bridge: invalid input or runner error (" + type(err).__name__ + ")")
