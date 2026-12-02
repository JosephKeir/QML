"""Compact build report for the v12m files.

Usage (from the repo directory):
    python scripts/qbuild.py                  # the v12m top modules
    python scripts/qbuild.py SemBack Proof    # short names, or full QML.QML_v12m_X
    python scripts/qbuild.py -n 30 SemBack    # keep up to 30 lines per message
    python scripts/qbuild.py --strict         # also fail on a sorry or a long line (CI)

Prints each error, and each warning from a v12m file, cut to a few lines; skips the noisy
legacy files and CRLF-only `Leibniz` warnings; then reports v12m `sorry`s, lines over 100
characters, and one summary line.
"""
import glob
import io
import re
import subprocess
import sys

TOP = ["ProofLib", "BCompactness", "Compactness", "StrongD", "LeibnizProof", "ArrowCheck", "BFairS", "BAliasW", "BDecodeLimit", "RetForget", "BLimitRet", "BBackTail", "BBackTruth", "BBackLimit", "BRetTruth", "BRetTruthW", "BRetOut", "BTruthS", "BRetCongr", "GFlat", "GLaws", "NoBComplete", "GCluCompleteness", "CubeComplete", "RetLift", "RetLiftN", "RetLiftW", "RetGPack", "RetUnlift", "RetUnliftC", "GLoopLimit", "GHubLimit", "Cone", "ProofAdmissible", "SemAdmissible", "GKCut", "GKToND", "GKSubform", "GKSubSharp", "GKInterp", "FineExample", "HereOpt", "SemEqH", "TCanonKTAll", "GKNFromND", "OptComplete", "ReadNamesDFunc", "SemReadNamesD", "FlatCtx", "GEntry", "FreshWit", "WitSplit", "GEdgeWit", "GChildWit", "WitRead", "WitSplitW", "GAbsWit", "WitRealise", "GRealWit", "GRealStepW", "OAFlat", "UpDerived", "OBOps", "OBFlat", "OBEdgeType"]
NOISE = ("✔", "⣿", "info:", "trace:", "Note: This linter")
HEAD = re.compile(r"^(error|warning): ")


def module(name):
    return name if name.startswith("QML.") else "QML.QML_v12m_" + name


def main(argv):
    sys.stdout.reconfigure(encoding="utf-8")
    keep = 8
    strict = "--strict" in argv
    argv = [a for a in argv if a != "--strict"]
    if argv[:1] == ["-n"]:
        keep, argv = int(argv[1]), argv[2:]
    mods = [module(m) for m in (argv or TOP)]
    proc = subprocess.run(["lake", "build", *mods], capture_output=True, text=True,
                          encoding="utf-8", errors="replace")
    lines = (proc.stdout + proc.stderr).splitlines()

    msgs, cur = [], None
    for line in lines:
        if line.startswith(NOISE) or not line.strip():
            continue
        if HEAD.match(line):
            cur = [line]
            msgs.append(cur)
        elif line.startswith(("✖", "⚠", "Build completed", "Some required",
                              "error: build failed", "- QML")):
            cur = None
        elif cur is not None:
            cur.append(line)

    shown = 0
    for m in msgs:
        head = m[0]
        if head.startswith("warning:") and ("QML_v12m_" not in head or "Leibniz.lean" in head):
            continue
        if "Lean exited with code" in head or head == "error: build failed":
            continue
        shown += 1
        print("\n".join(m[:keep]))
        if len(m) > keep:
            print(f"  ... ({len(m) - keep} more lines)")

    sorries, longs = [], []
    for path in sorted(glob.glob("QML/QML_v12m_*.lean")):
        text = io.open(path, encoding="utf-8", newline="").read()
        for i, l in enumerate(text.splitlines(), 1):
            if re.search(r"\bsorry\b", l) and not l.lstrip().startswith("--"):
                sorries.append(f"{path}:{i}")
            if len(l) > 100:
                longs.append(f"{path}:{i}")
    for s in sorries:
        print("sorry:", s)
    for s in longs:
        print("long line:", s)
    # The proof library stays computable and free of `Classical.choice` (user, 2026-11-29):
    # `scripts/choice_check.lean` lists offenders in `QML_v12m_ProofLib`'s import closure.
    choice = []
    if strict and proc.returncode == 0:
        chk = subprocess.run(["lake", "env", "lean", "scripts/choice_check.lean"],
                             capture_output=True, text=True, encoding="utf-8", errors="replace")
        out = (chk.stdout + chk.stderr).splitlines()
        choice = [l for l in out if l.startswith(("CHOICE ", "NONCOMPUTABLE "))]
        if not any(l.startswith(("CHOICE-OK", "CHOICE-FAIL")) for l in out):
            choice.append("choice check did not run: " + " | ".join(out[:3]))
        for l in choice[:keep * 4]:
            print("choice:", l)
        if len(choice) > keep * 4:
            print(f"  ... ({len(choice) - keep * 4} more)")
    code = proc.returncode or (1 if strict and (sorries or longs or choice) else 0)
    status = "OK" if code == 0 else "FAILED"
    extra = f", {len(choice)} choice" if strict else ""
    print(f"== {status}: {len(mods)} target(s), {shown} message(s), "
          f"{len(sorries)} sorry, {len(longs)} long line(s){extra}")
    return code


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
