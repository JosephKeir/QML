"""Compact build report for the v12m, v13 and v14 files.

Usage (from the repo directory):
    python scripts/qbuild.py                  # the v12m, v13 and v14 top modules
    python scripts/qbuild.py SemBack Proof    # short names, or full QML.QML_v12m_X
    python scripts/qbuild.py 13/Soundness     # a v13 module (QML.QML_v13_Soundness)
    python scripts/qbuild.py 14/CraigMain     # a v14 module (QML.QML_v14_CraigMain)
    python scripts/qbuild.py -n 30 SemBack    # keep up to 30 lines per message
    python scripts/qbuild.py --strict         # also fail on a sorry or a long line (CI)

Prints each error, and each warning from a v12m, v13 or v14 file, cut to a few lines; skips the
noisy legacy files and CRLF-only `Leibniz` warnings; then reports v12m, v13 and v14 `sorry`s,
lines over 100 characters, and one summary line.
"""
import glob
import io
import re
import subprocess
import sys

TOP = ["ProofLib", "BCompactness", "Compactness", "StrongD", "LeibnizProof", "ArrowCheck", "BFairS", "BAliasW", "BDecodeLimit", "RetForget", "BLimitRet", "BBackTail", "BBackTruth", "BBackLimit", "BRetTruth", "BRetTruthW", "BRetOut", "BTruthS", "BRetCongr", "GFlat", "GLaws", "NoBComplete", "GCluCompleteness", "CubeComplete", "RetLift", "RetLiftN", "RetLiftW", "RetGPack", "RetUnlift", "RetUnliftC", "GLoopLimit", "GHubLimit", "Cone", "ProofAdmissible", "SemAdmissible", "GKCut", "GKToND", "GKSubform", "GKSubSharp", "GKInterp", "FineExample", "HereOpt", "SemEqH", "TCanonKTAll", "GKNFromND", "OptComplete", "ReadNamesDFunc", "SemReadNamesD", "FlatCtx", "GEntry", "FreshWit", "WitSplit", "GEdgeWit", "GChildWit", "WitRead", "WitSplitW", "GAbsWit", "WitRealise", "GRealWit", "GRealStepW", "OAFlat", "UpDerived", "OBOps", "OBFlat", "OBEdgeUp"]
# The stacked core (docs/stacked-core-spec.md), as `13/` short names.
TOP13 = ["13/Completeness", "13/SeqSound", "13/SeqCut", "13/SeqSubst", "13/Lower", "13/SeqCraig", "13/SubstEta", "13/CraigGen", "13/TreeItp", "13/TreeCraig", "13/TreeNorm", "13/TreeConv"]
# The current development (docs/v14-plan.md): the modules no other v14 module imports.
TOP14 = ["14/Completeness", "14/CraigMain", "14/SeqSound", "14/Subformula", "14/Barcan",
         "14/USubst", "14/StrongD", "14/FlagMap", "14/FlagMapRestr", "14/BarcanSem",
         "14/ConsSys", "14/ConsFO", "14/ConsFlat", "14/GenConst", "14/DStrict", "14/WebExamples",
         "14/FlatExamples",
         "14/LinExist", "14/Iso", "14/IsoLaws", "14/NormalSub"]
NOISE = ("✔", "⣿", "info:", "trace:", "Note: This linter")
HEAD = re.compile(r"^(error|warning): ")


def module(name):
    if name.startswith("QML."):
        return name
    if name.startswith("13/"):
        return "QML.QML_v13_" + name[3:]
    if name.startswith("14/"):
        return "QML.QML_v14_" + name[3:]
    return "QML.QML_v12m_" + name


def main(argv):
    sys.stdout.reconfigure(encoding="utf-8")
    keep = 8
    strict = "--strict" in argv
    argv = [a for a in argv if a != "--strict"]
    if argv[:1] == ["-n"]:
        keep, argv = int(argv[1]), argv[2:]
    mods = [module(m) for m in (argv or TOP + TOP13 + TOP14)]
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
        ours = "QML_v12m_" in head or "QML_v13_" in head or "QML_v14_" in head
        if head.startswith("warning:") and (not ours or "Leibniz.lean" in head):
            continue
        if "Lean exited with code" in head or head == "error: build failed":
            continue
        shown += 1
        print("\n".join(m[:keep]))
        if len(m) > keep:
            print(f"  ... ({len(m) - keep} more lines)")

    sorries, longs = [], []
    for path in sorted(glob.glob("QML/QML_v12m_*.lean") + glob.glob("QML/QML_v13_*.lean")
                       + glob.glob("QML/QML_v14_*.lean")):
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
    # `scripts/choice_check.lean` lists offenders in `QML_v12m_ProofLib`'s import closure, and
    # `scripts/choice_check13.lean` in `QML_v13_Proof`'s, `scripts/choice_check14.lean` in the V14
    # proof library's.
    choice = []
    if strict and proc.returncode == 0:
        for script in ("scripts/choice_check.lean", "scripts/choice_check13.lean",
                       "scripts/choice_check14.lean"):
            chk = subprocess.run(["lake", "env", "lean", script], capture_output=True, text=True,
                                 encoding="utf-8", errors="replace")
            out = (chk.stdout + chk.stderr).splitlines()
            choice += [l for l in out if l.startswith(("CHOICE ", "NONCOMPUTABLE "))]
            if not any(l.startswith(("CHOICE-OK", "CHOICE-FAIL")) for l in out):
                choice.append(script + " did not run: " + " | ".join(out[:3]))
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
