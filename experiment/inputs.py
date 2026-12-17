"""Print one anonymous specimen, or check every specimen against its original digest and Lean."""

from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import json
import sys


ROOT = Path(__file__).resolve().parent


def specimens():
    lines = (ROOT / "Definitions.lean").read_text(encoding="utf-8").splitlines(keepends=True)

    # Ranges are inclusive, starting at line 1 of the original specimen.
    def select(*spans):
        return "".join(line for start, end in spans for line in lines[start - 1:end])

    a = select((1, 127), (139, 146), (154, 154), (166, 166))
    f = select((1, 16), (27, 28), (33, 42), (62, 63), (70, 76))
    g = (f.replace("n ∉ K e", "n ∈ K e")
          .replace("f2 Y K n ⊆ f2 Y K o", "f2 Y K o ⊆ f2 Y K n")
          .replace("p5 := Set.Subset.trans", "p5 := fun b c ↦ Set.Subset.trans c b"))

    def omit(*spans):
        return "".join(line for i, line in enumerate(a.splitlines(keepends=True), 1)
                       if not any(start <= i <= end for start, end in spans))

    return {
        "full": "".join(lines),
        "a": a,
        "b": select((1, 132), (139, 146), (154, 166)),
        "c": select((1, 201), (235, 236)),
        "d": select((1, 208), (235, 236)),
        "e": select((1, 318)),
        "f": f,
        "g": g,
        "h": omit((70, 74)),
        "i": omit((49, 52)),
        "j": omit((40, 42), (49, 52), (70, 74)),
    }


def main():
    inputs = specimens()
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("name", nargs="?", choices=inputs)
    parser.add_argument("--check", action="store_true", help="run from the project with lake env")
    args = parser.parse_args()
    if bool(args.name) == args.check:
        parser.error("choose a specimen name or --check")
    digests = json.loads((ROOT / "digests.json").read_text())
    if inputs.keys() != digests.keys():
        raise SystemExit("The list of specimens differs from the recorded list.")
    for key, text in inputs.items():
        if sha256(text.encode()).hexdigest() != digests[key]:
            raise SystemExit(f"Unexpected contents for {key}")
    if args.name:
        sys.stdout.buffer.write(inputs[args.name].encode())
        return
    with TemporaryDirectory() as folder:
        path = Path(folder) / "Definitions.lean"
        for key, text in inputs.items():
            path.write_bytes(text.encode())
            run(["lean", "-DwarningAsError=true", str(path)], check=True)
            print(f"{key} passed")


if __name__ == "__main__":
    main()
