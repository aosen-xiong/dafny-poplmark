"""Negative controls. Run after a clean make verify. Only temporary copies change."""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile


def reject(source, symbol, start, end, replacement):
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp) / "src"
        shutil.copytree(Path(__file__).parent / "src", root)
        path = root / source
        text = path.read_text()
        a = text.index(start)
        b = text.index(end, a + len(start))
        path.write_text(text[:a] + replacement + text[b:])
        cmd = [os.environ.get("DAFNY", "dafny"), "verify", "--filter-symbol=" + symbol + ".", source]
        run = subprocess.run(cmd, cwd=root, text=True, capture_output=True)
        output = run.stdout + run.stderr
        if run.returncode != 4 or not any(msg in output for msg in
                ["postcondition could not be proved", "assertion might not hold",
                 "precondition for this call could not be proved"]):
            raise RuntimeError(f"unexpected result for {symbol}\n{output}")
        print("Rejected", symbol, start.strip(), flush=True)


if __name__ == "__main__":
    reject("Part3.dfy", "Part3.Check", "    var cur := m;", "  // Partial",
           "    return Unknown,budget;\n  }\n\n")
    reject("Part3.dfy", "Part3.Check", "        return (if cur == n", "\n",
           "        return (if cur == n then Yes else No),0;")
    reject("Part1A.dfy", "Part1A.Examples", "Sub([t.bound]+g", ",s.body,t.body,b)",
           "Sub([s.bound]+g")
    reject("Part2B.dfy", "Part2B.MatchTyped", "Fill(Lift(v,k))", "))\n", "Fill(v)")
    reject("Part2B.dfy", "Part2B.Preservation", "Next(Proj(a.outcome,m.key))", "\n",
           "Next(a.outcome)")
