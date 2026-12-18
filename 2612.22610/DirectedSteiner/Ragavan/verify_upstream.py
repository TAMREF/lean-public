"""Check the complete thm_stages dependency closure against an upstream checkout or tarball.

Run python3 verify_upstream.py PATH from this directory. PATH names either the
design-pir-quasipolylog source root or its GitHub source archive at COMMIT.
The verifier reads files in place. It never extracts or executes upstream code.
"""

import argparse
from hashlib import sha256
from pathlib import Path
import re
import tarfile


COMMIT = "6203cfaf4395ca8766fccf9d39d126dfcd861de9"
MANIFEST = "410215c585b3c78bbb38196e6a8e957e9f7a0f9a08bcd6983ad1445285ac25bc"
LICENSE = "3552d5e133f222326b5cbdca58d3a6b54df6653198a703f63c228fd106842c02"
ROOT = Path(__file__).resolve().parent

IMPORTS = """import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.Combinatorics.Colex
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases"""

EXTRA_IMPORTS = {
    "Lib/Lowering/PackedRows.lean": "import Mathlib.Algebra.CharP.Pi",
    "Lib/RowPoly/CodePolynomial.lean": "import Mathlib.InformationTheory.Hamming",
    "Lib/RowPoly/LetterWeights.lean": (
        "import Mathlib.FieldTheory.Finite.Trace\n"
        "import Mathlib.LinearAlgebra.BilinearForm.Properties"
    ),
    "Lib/RowPoly/WordPolynomials.lean": "import Mathlib.Algebra.MvPolynomial.CommRing",
}

# API renames within proofs in the pinned snapshot.
RENAMES = {
    "Finsupp.zero_apply": "_root_.zero_apply",
    "Finsupp.add_apply": "_root_.add_apply",
    "Finset.sum_apply'": "_root_.sum_apply",
    "MvPolynomial.coeff_sub": "AddMonoidAlgebra.coeff_sub_apply",
    "LinearEquiv.coe_coe": "LinearEquiv.coe_toLinearMap",
    "IsConcreteLE.not_le_iff_exists": "not_le_iff_exists_mem_notMem",
    "nonempty_iff_ne_empty.mpr": "ne_empty_iff_nonempty.mp",
}

# Mathlib now tests equality in the opposite direction in both coefficient formulas.
PROOF_EDITS = {
    "Lib/RowPoly/CodePolynomial.lean": {
        "[sum_ite_eq, mem_univ, ite_true]": "[sum_ite_eq', mem_univ, ite_true]",
        "Finsupp.single_apply, sum_map, sum_filter]":
            "Finsupp.single_apply, sum_map, sum_filter,\n      eq_comm (a := i)]",
    },
    "Lib/RowPoly/WordPolynomials.lean": {
        "rw [ite_eq_left h.2]": "rw [ite_eq_left h.2.symm]",
        "rw [← he, wordExponents_support": "rw [he, wordExponents_support",
        "by rwa [heS]⟩": "by rw [heS]; exact he.symm⟩",
    },
}


def port(path, source):
    text = re.sub(r"^import DesignPIR\.", "import DirectedSteiner.Ragavan.", source,
                  flags=re.MULTILINE)
    text = text.replace("import Mathlib\n", IMPORTS + "\n")
    header, body = text.split("\n\n", 1)
    if path in EXTRA_IMPORTS:
        header += "\n" + EXTRA_IMPORTS[path]
    for edits in (RENAMES, PROOF_EDITS.get(path, {})):
        for old, new in edits.items():
            body = body.replace(old, new)
    return header + "\n\nset_option autoImplicit false\nset_option relaxedAutoImplicit false\n\n" + body


def verify(read):
    files = {}

    def visit(module):
        if module == "Mathlib":
            return
        path = module.replace(".", "/") + ".lean"
        if path in files:
            return
        if not path.startswith("DesignPIR/"):
            raise SystemExit(f"Unexpected upstream import {module}")
        data = read(path)
        for dependency in re.findall(r"^import (\S+)", data.decode(), re.MULTILINE):
            visit(dependency)
        files[path] = data

    visit("DesignPIR.Proofs.thm_stages")
    manifest = "".join(f"{sha256(data).hexdigest()}  {path}\n" for path, data in files.items())
    if sha256(manifest.encode()).hexdigest() != MANIFEST:
        raise SystemExit(f"Upstream sources do not match commit {COMMIT}")
    license_data = read("LICENSE")
    if sha256(license_data).hexdigest() != LICENSE or (ROOT / "LICENSE").read_bytes() != license_data:
        raise SystemExit("The upstream license or local license has changed")
    paths = {path.removeprefix("DesignPIR/") for path in files}
    actual = {p.relative_to(ROOT).as_posix() for p in ROOT.rglob("*.lean")}
    if actual != paths:
        raise SystemExit(f"Unexpected or missing modules {sorted(actual ^ paths)}")
    for path in sorted(paths):
        expected = port(path, files["DesignPIR/" + path].decode()).encode()
        if (ROOT / path).read_bytes() != expected:
            raise SystemExit(f"Unrecognized changes in {path}")
    print(f"Verified the license and all {len(files)} Lean sources at {COMMIT}.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    source = parser.parse_args().source
    if source.is_dir():
        verify(lambda path: (source / path).read_bytes())
    else:
        with tarfile.open(source) as archive:
            prefix = f"design-pir-quasipolylog-{COMMIT}/"
            verify(lambda path: archive.extractfile(prefix + path).read())
