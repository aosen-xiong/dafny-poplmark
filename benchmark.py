"""Run the official reduction suites from an intact challenge-03.zip."""
from hashlib import sha256
from pathlib import Path
import re
import sys
from time import perf_counter
from zipfile import ZipFile

from popl import Syntax, oracle, C, M

archive = Path(sys.argv[1])
if sha256(archive.read_bytes()).hexdigest() != "3a691d1e3e73961be9dd8f8e2319556d26694ce34be6f5f941970df226643385":
    raise ValueError("unexpected challenge archive")
print("test,task,steps,seconds,pass")
failed = False
with ZipFile(archive) as z:
    for suite in ("step", "eval"):
        text = z.read(f"challenge-03/{suite}.poplmark").decode()
        cases = re.split(r'test\s+"([^"]+)"\s*=', text)
        for name, data in zip(cases[1::2], cases[2::2]):
            syntax = Syntax()
            source, target, expected = re.split(r"--->\*?|output\s*:", data)
            m = syntax.parse(source)
            animate = target.strip() == "?"
            n = syntax.parse(expected if animate else target)
            for term in (m, n):
                if syntax.parse(syntax.render(term)) != term:
                    raise ValueError(f"round trip failed: {name}")
            start = perf_counter()
            if animate:
                task = "animate"
                result, steps = oracle.Animate(m), 1
                passed = result == M.Result_Next(n)
            elif suite == "step":
                task = "one"
                result, steps = oracle.One(m, n), 1
                passed = str(result).lower() == expected.strip()
            else:
                task = "check"
                result, steps = oracle.Check(m, n, 100000)
                passed = result == (C.Answer_Yes() if expected.strip() == "true" else C.Answer_No())
            elapsed = perf_counter() - start
            print(f'"{name}",{task},{steps},{elapsed:.6f},{passed}', flush=True)
            failed |= not passed
sys.exit(int(failed))
