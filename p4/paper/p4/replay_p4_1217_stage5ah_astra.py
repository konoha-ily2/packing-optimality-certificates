#!/usr/bin/env python3
"""Replay the fixed P4 simplex/crosspolytope stage 5ah, one Lean job at a time.

Run from any directory in the supplied tree:
    python paper/p4/replay_p4_1217_stage5ah_astra.py --check
    python paper/p4/replay_p4_1217_stage5ah_astra.py

Prerequisite: Python 3.9+, Git, the installed Lean toolchain named in
lean/lean-toolchain, and populated .lake/packages checkouts and Lean caches
for lean/lake-manifest.json. Prepare that pinned project separately (for
example, the usual Mathlib cache setup in lean/); this script does not
install packages or fetch files. Package Git revisions and the running
Lean binary's version/commit are checked. The cached external dependencies,
Lean kernel, and runtime are trusted; their Lean modules are not rebuilt.

No existing PackLean cache is read. PackLean.Formal.Spec and
PackLean.Formal.Polytope are prerequisite imports, so their five source
modules (including transitive project dependencies) are rebuilt first.
This supplement also checks the exact planted six-ball packing, the strict
octahedral minimum and edge conversion, heterogeneous inball results, the
stronger extra-piece lower bound, and the fixed-orientation comparator, and the general-dimensional exact ball
attainment at the threshold. Every PackLean and P4
module is compiled from a verified byte-for-byte
snapshot of the source paths below. Use the supplied source bytes; Git
line-ending conversion will be reported as a pin mismatch. The output
is a new directory under pp/logs. No analyses, release, submission, or
unrelated repository actions are performed or triggered.
"""
from __future__ import annotations

import argparse
import ctypes
from ctypes import wintypes
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[2]
LEAN = ROOT / "lean"
LOG_ROOT = ROOT / "pp" / "logs"
BASELINE_HEAD = "446257d77448d5ae8004c2f3b198d74554df299d"
LEAN_VERSION = "4.36.0-rc2"
LEAN_COMMIT = "b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a"
CONFIG_PINS = {
    "lean/lake-manifest.json": "f7723dd992d922341a6c15c94cb978a2e8b8936c6c62068a26b4e8e023a52572",
    "lean/lakefile.toml": "16b77600431e0fe464ee3b23d09241ba936bd3345cbe680d9081d36dfcd61dd6",
    "lean/lean-toolchain": "11c697aebe5b539d74f5069e497a588e7dfab1c4eeb74313f28357e351c55ca3",
}
# Topological order: 5 PackLean prerequisite modules, then 52 P4 modules.
# The separately generated public axiom audit is a 58th Lean invocation,
# not one of the 57 pinned source modules.
MODULE_PINS = (
    ("PackLean.Formal.Spec", "lean/PackLean/Formal/Spec.lean", "cada5e090272f2fd9a09b25d91714b9c2f502c2d34b37c545f0776887ddb1703"),
    ("PackLean.AxiomAudit", "lean/PackLean/AxiomAudit.lean", "226f483b1acea1c9c146b4ccecde4ea2cc5e15b4bf61aa2cb7132b8394b560b6"),
    ("PackLean.D28.Core", "lean/PackLean/D28/Core.lean", "ac1ab424e05cb2ebfc1e46350e88d63ba3e630cd072a9b5a4f24e8de4e2a95d0"),
    ("PackLean.Formal.FieldSem", "lean/PackLean/Formal/FieldSem.lean", "c21d34ed818499a419c53be86822e3628b58ea5b8cfafb00b251d6a9a0a0b1d4"),
    ("PackLean.Formal.Polytope", "lean/PackLean/Formal/Polytope.lean", "383bb0bc75284a6eeb8304a205f8f52dfa704691f43aa1de9d648bbbe83999bf"),
    ("p4_simplex_pigeonhole_1217_astra", "plan/codex_batch/p4_simplex_pigeonhole_1217_astra.lean", "c389060937a1a9da7af17863a928e13d52ec3a63d1204a20f41aed701886f735"),
    ("p4_simplex_flag_cover_1217_astra", "plan/codex_batch/p4_simplex_flag_cover_1217_astra.lean", "68a7bd7601fb3f2dda37de3b5075e3fe382531c6cf93da183b1edb85543dc177"),
    ("p4_simplex_cell_1217_astra", "plan/codex_batch/p4_simplex_cell_1217_astra.lean", "726319806c4d588d429df06b61b81070973bdd81c592fb6ba6bd7ff00cc97ca7"),
    ("p4_simplex_gram_distance_1217_astra", "plan/codex_batch/p4_simplex_gram_distance_1217_astra.lean", "970ffa9888024796bf3a94786189de41b1e5efa2b45a5308231347066b24105b"),
    ("p4_simplex_cell_geometry_1217_dot", "plan/codex_batch/p4_simplex_cell_geometry_1217_dot.lean", "7c9f00c0ca473c7a194948c79832e39025b0a68c925121461de93b00ed2cf420"),
    ("p4_simplex_walls_1217_astra", "plan/codex_batch/p4_simplex_walls_1217_astra.lean", "adcdd55dfeb5046e7d7a556fb8fdcdb586940cc18bdf45c97071edda116e5587"),
    ("p4_packing_inballs_1217_astra", "plan/codex_batch/p4_packing_inballs_1217_astra.lean", "1cb6723295aab4a45c7949336f39a2cdf68fb9411d42497704698a878223da28"),
    ("p4_simplex_center_theorem_1217_astra", "plan/codex_batch/p4_simplex_center_theorem_1217_astra.lean", "918be5763934c1baa69bba8874354f20ec84304c9e193a31f4514e20a51abbda"),
    ("p4_near_central_1217_astra", "plan/codex_batch/p4_near_central_1217_astra.lean", "ffb72f9ee622fe3c72f1a260183e3ae6bf9d8f060cdbe46e6d9716dfae92650b"),
    ("p4_near_vertex_1217_astra", "plan/codex_batch/p4_near_vertex_1217_astra.lean", "0c7e2be3f344d363d2d1a0142400747e57ebc1c13ebc9f6da7371d4a700eb3f2"),
    ("p4_quantitative_budget_1217_dot", "plan/codex_batch/p4_quantitative_budget_1217_dot.lean", "88094626c9fc9cfb81033bc0c897f67edceb9b674312632572c8b2a10546c7f2"),
    ("p4_weak_separation_1217_astra", "plan/codex_batch/p4_weak_separation_1217_astra.lean", "ff9aafbdb7458d80c76905b230cc73e1050d8f01b894f01e4eb1d71cd5fd3072"),
    ("p4_contact_stability_1217_astra", "plan/codex_batch/p4_contact_stability_1217_astra.lean", "1347d1249ca0eea17a7a6499a4e08e4623b9cf74b3102a654aeee425e513367d"),
    ("p4_near_sign_rounding_1217_astra", "plan/codex_batch/p4_near_sign_rounding_1217_astra.lean", "19e6996f9c6b372e5d21b88fe21052965863d6ff3614ed3baff3bf0380477ad7"),
    ("p4_hadamard_core_1217_astra", "plan/codex_batch/p4_hadamard_core_1217_astra.lean", "1e18cf4b5fe4e7e3e5c387071eb462de56f55163e003d4fb7f022ae8fd673cf3"),
    ("p4_hadamard_geometry_bridge_1217_astra", "plan/codex_batch/p4_hadamard_geometry_bridge_1217_astra.lean", "4effba8a4ccfb71af75809401291a60a8678bc7531111bc6727c31d62d86ff15"),
    ("p4_quantitative_hadamard_rounding_1217_astra", "plan/codex_batch/p4_quantitative_hadamard_rounding_1217_astra.lean", "097276959f0b100f3f1fde419f44382c569d4dfa0a3f9840851c7a7e2735888c"),
    ("p4_quantitative_contact_bridge_1217_astra", "plan/codex_batch/p4_quantitative_contact_bridge_1217_astra.lean", "cc174c20f19cbd5cc0e0d126ca9fb490d91405d0e1e2b35ec259dca19823c7d5"),
    ("p4_critical_axis_tests_1217_dot", "plan/codex_batch/p4_critical_axis_tests_1217_dot.lean", "3469a1a66685a8a8504ea913d834228711e1df0b5fed1ce554e0daa4c832ad7d"),
    ("p4_hadamard_from_axis_1217_dot", "plan/codex_batch/p4_hadamard_from_axis_1217_dot.lean", "6f771f0b0a77338d1b060f07cc5d8509d5f73ba192c29c6cbce80e1ecf3f6615"),
    ("p4_crosspoly_body_1217_astra", "plan/codex_batch/p4_crosspoly_body_1217_astra.lean", "6c68bd50aaa41f65aa5a315f4698d28b636eee0a5893a6697885e00d0038f080"),
    ("p4_critical_contact_support_1217_astra", "plan/codex_batch/p4_critical_contact_support_1217_astra.lean", "9cbf2d05facbed3a2b2884f228df226171852ee25a8de95e8d4c4f68d6d3782c"),
    ("p4_hadamard_critical_centers_1217_dot", "plan/codex_batch/p4_hadamard_critical_centers_1217_dot.lean", "fad699adf8b73caf25519a1d2674f599467a1c718889fa53881db071d8f25cf9"),
    ("p4_hadamard_placed_1217_dot", "plan/codex_batch/p4_hadamard_placed_1217_dot.lean", "91f573994f1a0a448711cbdc30d2a48a7bc7988ea9fcac7d1c274a46c78d3767"),
    ("p4_simplex_hadamard_forward_1217_dot", "plan/codex_batch/p4_simplex_hadamard_forward_1217_dot.lean", "63c5f5b5c450a2335069dbf2cd51427118cd9d6e62d00ff874df4cf427fdca55"),
    ("p4_simplex_boundary_1217_dot", "plan/codex_batch/p4_simplex_boundary_1217_dot.lean", "f3d338b21a6e6e7c8fbf35f0bacbacc4e23012712dc430d2bb64c09b6c4bf958"),
    ("p4_crosspoly_feasible_1217_astra", "plan/codex_batch/p4_crosspoly_feasible_1217_astra.lean", "e01cc4f17cffc69056825ef37d07e79f05c953b98bf29f2992e9afaba45fa809"),
    ("p4_quantitative_packing_1217_dot", "plan/codex_batch/p4_quantitative_packing_1217_dot.lean", "1d7ddc84eeb047bd7ed946928fe3d374f2d449242d9362a533a8b3d54c2f5828"),
    ("p4_hadamard_witness_1217_astra", "plan/codex_batch/p4_hadamard_witness_1217_astra.lean", "afa60853d711307c249e1763d424a91c7cb3760a5692174480b5d52300bc7165"),
    ("p4_equal_gram_isometry_1217_astra", "plan/codex_batch/p4_equal_gram_isometry_1217_astra.lean", "bd2fb62a66ceb9d78a025225aab4bd49ba2390a6e5ee4bb440fb6870319c1a0b"),
    ("p4_transport_packing_1217_astra", "plan/codex_batch/p4_transport_packing_1217_astra.lean", "43463293a39e1ad5772a87f30cb14b33870990ee6cb14524d2a370b8cc940f7c"),
    ("p4_hadamard_reverse_1217_astra", "plan/codex_batch/p4_hadamard_reverse_1217_astra.lean", "0f7159a115a16f2143bcd866c03b686609733fde0952fc2ba5688456646bd935"),
    ("p4_crosspoly_proper_rotations_1217_astra", "plan/codex_batch/p4_crosspoly_proper_rotations_1217_astra.lean", "7ab13e4d3f21d64d1a841f12d2100c91775a6728c88cd5d362b6fabff52ab49e"),
    ("p4_regular_simplex_exists_1217_astra", "plan/codex_batch/p4_regular_simplex_exists_1217_astra.lean", "bebf06ab7fe946d2d43fa369169bf94225f78df77787b78539b3154f51eaffe7"),
    ("p4_extra_piece_gap_verified_1217_astra", "plan/codex_batch/p4_extra_piece_gap_verified_1217_astra.lean", "2d6ba2bd61a538f690ab81f764a0b71a185e055434e822907a5f951ccef5ae53"),
    ("p4_extra_piece_gap_inball_packing_1217_astra", "plan/codex_batch/p4_extra_piece_gap_inball_packing_1217_astra.lean", "777d0373785f07ad90049d8ba53597434a5f5a98c3f0cd550a34e0b76088d3ae"),
    ("p4_tetra_bound_1217", "plan/codex_batch/p4_tetra_bound_1217.lean", "3077712a2bba0b329630eb9b574f4175a5585ecd14f9c4199bdb9846610af9e1"),
    ("p4_tetra_ball_packing_1217_dot", "plan/codex_batch/p4_tetra_ball_packing_1217_dot.lean", "9e6bc0ed0cd7741a554d49a1509c9941e8194785211892e01a07c19c13cd6e48"),
    ("p4_mixed_centres_1217_dot", "plan/codex_batch/p4_mixed_centres_1217_dot.lean", "81f3957b298735b42e234d00dd0a1666b01a1d1b96f54023c8a754aee059728e"),
    ("p4_low_dimensions_1217_dot", "plan/codex_batch/p4_low_dimensions_1217_dot.lean", "87ea9e648296a626871f33421f74807df628cac748215c354bd0289fb33ab533"),
    ("p4_edge_units_1217_dot", "plan/codex_batch/p4_edge_units_1217_dot.lean", "636101777bf742d4215a0f1702ba60eab7e823851cd26f4948e153cc774600ea"),
    ("p4_compact_witness_1217_dot", "plan/codex_batch/p4_compact_witness_1217_dot.lean", "6d14122d290f9fd362510a6aaea7ca72c55ab587053aea423365f9ed5aa32cbb"),
    ("p4_tetra6_octa_geometry_1217_astra", "plan/codex_batch/p4_tetra6_octa_geometry_1217_astra.lean", "d1dac87aec176bb92d365d5179dd3a81f4f75cef42f46a9010c83210ad00e629"),
    ("p4_tetra6_cell_equality_1217_astra", "plan/codex_batch/p4_tetra6_cell_equality_1217_astra.lean", "2cd222f2a0dcbb0716b54f7d4947c14ba817419f2d59eaebedecff8ec38c446f"),
    ("p4_tetra6_octa_strict_1217_astra", "plan/codex_batch/p4_tetra6_octa_strict_1217_astra.lean", "31b552fab39a838484dd07078e61274e0c22ae5ff952dd80201d61982dd548af"),
    ("p4_tetra6_all_centres_1217_astra", "plan/codex_batch/p4_tetra6_all_centres_1217_astra.lean", "a775ab9931241fe662d0c0e6c37036b77cfa1ff15efd14503b7350a705c038b3"),
    ("p4_tetra6_strict_minimum_1217_dot", "plan/codex_batch/p4_tetra6_strict_minimum_1217_dot.lean", "4673fe33a42a8b1c1dadcedff71bdf889d2aa3679f30d670c4c852f67b5ce919"),
    ("p4_fixed_tetra_comparator_1217_astra", "plan/codex_batch/p4_fixed_tetra_comparator_1217_astra.lean", "5be64b32b121b323e971a2c28e77a16721e4dfcf52ca184024f7258d4eca6c1c"),
    ("p4_sharp_extra_gap_stage5z_1217_astra", "plan/codex_batch/p4_sharp_extra_gap_stage5z_1217_astra.lean", "46b69d093ee0f24396ddf2c1f3c0090ac7f075ca774d6c6e482d30ba3dc7916d"),
    ("p4_sharp_extra_gap_constants_stage5z_1217_astra", "plan/codex_batch/p4_sharp_extra_gap_constants_stage5z_1217_astra.lean", "11034e79f35fccb45df0b6b40a36d342c9cdc16eeb690505cd546450c47793e6"),
    ("p4_sharp_extra_gap_paper_comparison_stage5z_1217_astra", "plan/codex_batch/p4_sharp_extra_gap_paper_comparison_stage5z_1217_astra.lean", "05b813e9b0bfc7359f4fe6f19a5d194e2955b6186e78b500b837ba2e93e256b7"),
    ("p4_simplex_balls_threshold_1217_dot", "plan/codex_batch/p4_simplex_balls_threshold_1217_dot.lean", "e75922e057c518ffa238cf566ee4a01b38bacf102bc6a34b0ee17306843ca83a"),
)
PUBLIC = (
    ("p4_crosspoly_proper_rotations_1217_astra",
     "P4CrosspolyProper.simplex_crosspoly_proper_threshold_iff_hadamard"),
    ("p4_quantitative_packing_1217_dot",
     "P4QuantitativePacking.no_hadamard_gap_without_feasibility_premise"),
    ("p4_regular_simplex_exists_1217_astra",
     "P4RegularSimplexExists.exists_unit_regular_gram"),
    ("p4_extra_piece_gap_verified_1217_astra",
     "P4ExtraPieceGap.regular_simplex_extra_piece_centres"),
    ("p4_extra_piece_gap_inball_packing_1217_astra",
     "P4ExtraPieceGap.regular_simplex_extra_piece_inball_packing"),
    ("p4_tetra_bound_1217", "TetraSix.packing"),
    ("p4_tetra_bound_1217", "TetraSix.six_centres"),
    ("p4_tetra_ball_packing_1217_dot",
     "TetraSix.ballPacking_iff_centres"),
    ("p4_tetra_ball_packing_1217_dot",
     "TetraSix.six_ballPacking_iff"),
    ("p4_tetra_ball_packing_1217_dot",
     "TetraSix.mixed_inballs_bound"),
    ("p4_mixed_centres_1217_dot",
     "P4MixedCentres.mixed_simplex_inball_packing"),
    ("p4_low_dimensions_1217_dot",
     "P4LowDimensions.five_octahedra"),
    ("p4_low_dimensions_1217_dot",
     "P4LowDimensions.six_crosspolytopes_dim_four"),
    ("p4_low_dimensions_1217_dot",
     "P4LowDimensions.nine_crosspolytopes_dim_seven"),
    ("p4_edge_units_1217_dot",
     "P4EdgeUnits.edge_ratio"),
    ("p4_compact_witness_1217_dot",
     "P4CompactWitness.simplex_crosspoly_attains"),
    ("p4_tetra6_octa_strict_1217_astra",
     "TetraSixStrict.strictly_larger_at_every_placement"),
    ("p4_tetra6_all_centres_1217_astra",
     "TetraSixEquality.all_critical_centres"),
    ("p4_tetra6_strict_minimum_1217_dot",
     "TetraSixStrict.strict_infimum"),
    ("p4_tetra6_strict_minimum_1217_dot",
     "TetraSixStrict.strict_minimum_edge_ratio"),
    ("p4_fixed_tetra_comparator_1217_astra",
     "P4FixedTetra.fixed_four_tetrahedron_comparator"),
    ("p4_sharp_extra_gap_stage5z_1217_astra",
     "P4SharpExtra.regular_simplex_sharp_gap_inball_packing"),
    ("p4_sharp_extra_gap_constants_stage5z_1217_astra",
     "P4SharpExtra.sharpGap_eq_gapB"),
    ("p4_sharp_extra_gap_constants_stage5z_1217_astra",
     "P4SharpExtra.sharpGap_dim_three"),
    ("p4_sharp_extra_gap_paper_comparison_stage5z_1217_astra",
     "P4SharpExtra.regular_simplex_paper_radical_inball_packing"),
    ("p4_simplex_balls_threshold_1217_dot", "P4SimplexBalls.packing_at_threshold"),
)
ALLOWED_AXIOMS = frozenset(("propext", "Classical.choice", "Quot.sound"))
IMPORT = re.compile(r"^\s*(?:(?:public|private|meta)\s+)?import\s+([\w.]+)\b", re.M)
AXIOM_OPEN = re.compile(r"^'[\w.]+' depends on axioms: \[")
AXIOM_ROW = re.compile(
    r"'([\w.]+)' (?:depends on axioms: \[([^\[\]]*)\]|does not depend on any axioms)"
)
AXIOM_LIST = re.compile(r"\s*[\w.]+(?:\s*,\s*[\w.]+)*\s*")
WINDOW_FLAGS = ((subprocess.CREATE_NO_WINDOW | subprocess.BELOW_NORMAL_PRIORITY_CLASS)
                if os.name == "nt" else 0)


class ReplayError(Exception):
    """A preflight, compiler, or public proof-audit failure."""


def pinned_bytes(rel: str, expected: str) -> bytes:
    path = (ROOT / rel).resolve(strict=True)
    if not path.is_relative_to(ROOT):
        raise ReplayError(f"source outside the proof tree: {rel}")
    data = path.read_bytes()
    actual = hashlib.sha256(data).hexdigest()
    if actual != expected:
        raise ReplayError(f"source SHA-256 mismatch for {rel}: {actual}; expected {expected}")
    print(f"{actual}  {rel}", flush=True)
    return data


def capture(args: list[str], cwd: Path, env: dict[str, str], timeout: int = 45) -> str:
    result = subprocess.run(
        args, cwd=cwd, env=env, timeout=timeout, stdin=subprocess.DEVNULL,
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding="utf-8",
        errors="replace", check=False, creationflags=WINDOW_FLAGS,
    )
    if result.returncode:
        raise ReplayError(f"{' '.join(args)} exited {result.returncode}: {result.stdout.strip()}")
    return result.stdout.strip()


def preflight() -> tuple[str, dict[str, str], list[Path], dict[str, bytes]]:
    print(f"Project source inventory baseline: {BASELINE_HEAD} (individual file hashes below)", flush=True)
    configs = {rel: pinned_bytes(rel, pin) for rel, pin in CONFIG_PINS.items()}
    sources = {}
    all_modules = {name for name, _, _ in MODULE_PINS}
    if (len(all_modules),len(MODULE_PINS),len(PUBLIC),len({name for _, name in PUBLIC})) != (57,57,26,26):
        raise ReplayError("unexpected Stage 5ah inventory or duplicate declaration")
    for name, rel, pin in MODULE_PINS:
        data = pinned_bytes(rel, pin)
        for dep in IMPORT.findall(data.decode("utf-8-sig")):
            if dep.startswith(("p4_", "PackLean.")) and dep not in sources:
                raise ReplayError(f"{name}: missing or not yet ordered project import {dep}")
        sources[name] = data
    if any(module not in all_modules for module, _ in PUBLIC):
        raise ReplayError("public audit references an unpinned module")

    # Ignore ambient search paths and toolchain overrides. The Lean project
    # directory selects the required elan toolchain during version checking.
    env = dict(os.environ)
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "ELAN_TOOLCHAIN"):
        env.pop(key, None)
    env["LEAN_NUM_THREADS"] = "1"
    env["GIT_OPTIONAL_LOCKS"] = "0"
    lean_bin = shutil.which("lean", path=env.get("PATH"))
    git_bin = shutil.which("git", path=env.get("PATH"))
    if not lean_bin or not git_bin:
        raise ReplayError("lean and git must be available on PATH")
    launcher = shutil.which("elan", path=env.get("PATH"))
    if launcher:
        lean_bin = capture([launcher, "which", "lean"], LEAN, env)
    version = capture([lean_bin, "--version"], LEAN, env)
    if f"version {LEAN_VERSION}," not in version or f"commit {LEAN_COMMIT}" not in version:
        raise ReplayError(f"unexpected Lean binary: {version}")
    print(version, flush=True)

    manifest = json.loads(configs["lean/lake-manifest.json"].decode("utf-8-sig"))
    packages = LEAN / manifest["packagesDir"]
    cache_dirs = []
    for pkg in manifest["packages"]:
        checkout = (packages / pkg["name"]).resolve(strict=True)
        if not checkout.is_relative_to(ROOT):
            raise ReplayError(f"dependency checkout outside the proof tree: {checkout}")
        rev = capture([git_bin, "rev-parse", "--verify", "HEAD"], checkout, env)
        if rev != pkg["rev"]:
            raise ReplayError(f"dependency {pkg['name']} uses {rev}; expected {pkg['rev']}")
        lib = (checkout / ".lake" / "build" / "lib" / "lean").resolve()
        # The pinned Cli checkout has no prebuilt imports in this proof graph.
        if pkg["name"] == "Cli" and not lib.is_dir():
            print(f"{rev}  package Cli (no module cache needed)", flush=True)
            continue
        if not lib.is_relative_to(ROOT) or not lib.is_dir():
            raise ReplayError(f"missing project-local module cache: {lib}")
        if pkg["name"] == "mathlib" and not (lib / "Mathlib.olean").is_file():
            raise ReplayError(f"Mathlib.olean missing from {lib}; prepare the pinned cache first")
        print(f"{rev}  package {pkg['name']}", flush=True)
        cache_dirs.append(lib)
    return lean_bin, env, cache_dirs, sources


def fresh_output(requested: Path | None) -> Path:
    LOG_ROOT.mkdir(parents=True, exist_ok=True)
    log_root = LOG_ROOT.resolve(strict=True)
    if not log_root.is_relative_to(ROOT):
        raise ReplayError(f"output root outside the proof tree: {log_root}")
    if requested is None:
        return Path(tempfile.mkdtemp(prefix="p4_5ah_replay_1217_astra_", dir=log_root))
    out = (ROOT / requested).resolve()
    if out == log_root or not out.is_relative_to(log_root):
        raise ReplayError("--out must be a nonexistent directory under pp/logs")
    out.mkdir(exist_ok=False)
    return out


# Begin with 10 GiB headroom; stop our own current compiler below 9 GiB.
# This keeps one GiB above the 8-GiB project reserve at observed samples
# unless another process allocates across both levels between samples.
GIB = 1 << 30
START_HEADROOM = 10 * GIB
ABORT_HEADROOM = 9 * GIB


class MemoryStatus(ctypes.Structure):
    _fields_ = [
        ("dwLength", wintypes.DWORD), ("dwMemoryLoad", wintypes.DWORD),
        *[(name, ctypes.c_ulonglong) for name in (
            "ullTotalPhys", "ullAvailPhys", "ullTotalPageFile", "ullAvailPageFile",
            "ullTotalVirtual", "ullAvailVirtual", "ullAvailExtendedVirtual")],
    ]


def memory_bytes() -> tuple[int, int] | None:
    if os.name != "nt":
        return None
    state = MemoryStatus()
    state.dwLength = ctypes.sizeof(state)
    if not ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(state)):
        raise ReplayError("GlobalMemoryStatusEx failed")
    return int(state.ullAvailPhys), int(state.ullAvailPageFile)


def start_memory() -> tuple[int, int] | None:
    deadline = time.monotonic() + 300
    state = memory_bytes()
    waiting = False
    while state is not None and min(state) < START_HEADROOM:
        if not waiting:
            print("WAIT MEMORY (requires 10 GiB physical and commit headroom)", flush=True)
            waiting = True
        if time.monotonic() >= deadline:
            raise ReplayError("memory below start headroom for five minutes")
        time.sleep(2)
        state = memory_bytes()
    return state


def do_lean(args: list[str], env: dict[str, str], log: Path) -> str:
    start = time.monotonic()
    min_headroom = start_memory()
    with log.open("xb") as f:
        with subprocess.Popen(
            args, cwd=LEAN, env=env, stdin=subprocess.DEVNULL, stdout=f,
            stderr=subprocess.STDOUT, creationflags=WINDOW_FLAGS,
        ) as result:
            print(f"LEAN {log.stem} pid={result.pid}", flush=True)
            deadline = time.monotonic() + 1200
            while result.poll() is None:
                state = memory_bytes()
                if state is not None:
                    min_headroom = tuple(map(min, zip(min_headroom, state)))
                    if min(state) < ABORT_HEADROOM:
                        result.terminate()
                        result.wait(timeout=5)
                        raise ReplayError(f"own Lean stopped at memory guard: {log}; physical/commit bytes={state}")
                if time.monotonic() >= deadline:
                    result.kill()
                    result.wait(timeout=5)
                    raise ReplayError(f"Lean timeout: {log}")
                try:
                    result.wait(timeout=0.5)
                except subprocess.TimeoutExpired:
                    pass
            if min_headroom is not None:
                print(f"MEM {log.stem} min_phys={min_headroom[0]/GIB:.3f} GiB "
                      f"min_commit={min_headroom[1]/GIB:.3f} GiB", flush=True)
    if result.returncode:
        raise ReplayError(f"Lean exited {result.returncode}: {log}")
    output = log.read_text(encoding="utf-8", errors="replace")
    if "declaration uses 'sorry'" in output:
        raise ReplayError(f"Lean reported a sorry placeholder: {log}")
    print(f"PASS {log.stem} ({time.monotonic() - start:.1f} s)", flush=True)
    return output


def parse_public_audit(output: str) -> None:
    expected = {decl for _, decl in PUBLIC}
    proof_axioms = {}
    lines = iter(enumerate(output.splitlines(), 1))
    for line_no, line in lines:
        record = line.strip()
        if not record:
            continue
        # Lean's pretty-printer may wrap a long, bracketed axiom list.
        # Only an opened list may consume lines, and only indented nonempty
        # continuations may belong to it. A following declaration must be
        # parsed separately, not swallowed by an unterminated record.
        if AXIOM_OPEN.match(record):
            while "]" not in record:
                continuation = next(lines, None)
                if continuation is None:
                    raise ReplayError(f"unterminated Lean axiom output at line {line_no}: {record}")
                _, tail = continuation
                if not tail.startswith((" ", "\t")) or not tail.strip():
                    raise ReplayError(f"invalid Lean axiom continuation at line {line_no}: {record}")
                record += "\n" + tail
        m = AXIOM_ROW.fullmatch(record.rstrip())
        if m is None:
            raise ReplayError(f"unrecognized Lean axiom output at line {line_no}: {record}")
        name, payload = m.groups()
        if name not in expected or name in proof_axioms:
            raise ReplayError(f"unexpected or duplicate public audit row at line {line_no}: {name}")
        deps = frozenset()
        if payload is not None:
            if AXIOM_LIST.fullmatch(payload) is None:
                raise ReplayError(f"invalid Lean axiom list at line {line_no}: {record}")
            words = [word.strip() for word in payload.split(",")]
            deps = frozenset(words)
            if len(deps) != len(words):
                raise ReplayError(f"duplicate axiom in public audit row at line {line_no}: {name}")
        if deps - ALLOWED_AXIOMS:
            raise ReplayError(f"{name} uses nonstandard axioms: {', '.join(sorted(deps - ALLOWED_AXIOMS))}")
        proof_axioms[name] = deps
    if expected != proof_axioms.keys():
        raise ReplayError(f"missing public axiom audit: {', '.join(sorted(expected - proof_axioms.keys()))}")
    for _, name in PUBLIC:
        print(f"AXIOMS {name}: {', '.join(sorted(proof_axioms[name])) or '(none)'}", flush=True)

def write_audit_source(src: Path) -> Path:
    audit = src / "P4PublicReplayAudit.lean"
    imports = "".join(f"import {m}\n" for m in dict.fromkeys(m for m, _ in PUBLIC))
    audits = "".join(f"#print axioms {d}\n" for _, d in PUBLIC)
    with audit.open("x", encoding="utf-8", newline="\n") as f:
        f.write(imports + "\n" + audits)
    return audit


def replay(out: Path, lean_bin: str, env: dict[str, str],
           cache_dirs: list[Path], sources: dict[str, bytes]) -> None:
    src, compiled, logs = (out / sub for sub in ("source", "olean", "logs"))
    for target in (src, compiled, logs):
        target.mkdir()
    # Do not include the worktree's .lake/build/lib/lean or any previous
    # experimental cache. Project imports resolve to the ordered new cache.
    env = env | {"LEAN_PATH": os.pathsep.join(map(str, (compiled, *cache_dirs)))}
    base_args = [lean_bin, "-j", "1", f"--root={src}"]
    audit = write_audit_source(src)
    manifest = {
        "stage": "LB1 5ah A4",
        "runner_pid": os.getpid(),
        "runner_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "toolchain_version": LEAN_VERSION,
        "toolchain_commit": LEAN_COMMIT,
        "threads": 1,
        "windows_priority_class": "BelowNormal",
        "prerequisite_project_modules": 5,
        "p4_modules": 52,
        "pinned_module_count": len(sources),
        "ordered_modules": [
            {"module": name, "path": rel, "sha256": pin}
            for name, rel, pin in MODULE_PINS
        ],
        "configs": CONFIG_PINS,
        "external_packages": json.loads((LEAN / "lake-manifest.json").read_text(
            encoding="utf-8-sig"))["packages"],
        "external_packages_rebuilt": False,
        "generated_audit_separate_invocation": True,
        "generated_audit_sha256": hashlib.sha256(audit.read_bytes()).hexdigest(),
        "audit": [{"module": m, "declaration": d} for m,d in PUBLIC],
        "allowed_axioms": sorted(ALLOWED_AXIOMS),
        "windows_memory_guard": {
            "physical_and_commit_reserve_GiB": 8, "start_GiB": 10,
            "terminate_own_compiler_below_GiB": 9, "sample_period_seconds": 0.5,
        },
    }
    with (out / "replay-manifest.json").open("x", encoding="utf-8") as f:
        json.dump(manifest, f, indent=2)
        f.write("\n")
    print(f"Fresh output: {out}; runner PID {os.getpid()}", flush=True)
    for name, data in sources.items():
        rel = Path(*name.split("."))
        source, olean = (root / rel.with_suffix(ext) for root, ext in ((src, ".lean"), (compiled, ".olean")))
        source.parent.mkdir(parents=True, exist_ok=True)
        olean.parent.mkdir(parents=True, exist_ok=True)
        source.write_bytes(data)
        do_lean(base_args + ["-o", str(olean), str(source)], env, logs / f"{name}.log")
        if not olean.is_file():
            raise ReplayError(f"compiler reported success but did not write {olean}")

    parse_public_audit(do_lean(base_args + [str(audit)], env, logs / "P4PublicReplayAudit.log"))
    receipt = {
        "result": "PASS",
        "pinned_modules_rebuilt": len(sources),
        "p4_modules": 52,
        "prerequisite_project_modules": 5,
        "generated_audit_invocations": 1,
        "audited_declarations": len(PUBLIC),
        "audit_log_sha256": hashlib.sha256((logs / "P4PublicReplayAudit.log").read_bytes()).hexdigest(),
        "manifest_sha256": hashlib.sha256((out / "replay-manifest.json").read_bytes()).hexdigest(),
    }
    with (out / "replay-receipt.json").open("x", encoding="utf-8") as f:
        json.dump(receipt, f, indent=2)
        f.write("\n")
    print(f"== P4 STAGE5AH FULL REPLAY PASS: {len(sources)} fresh modules, 1 audit invocation, {len(PUBLIC)} public declarations", flush=True)


def main() -> int:
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--check", action="store_true", help="verify inputs and dependency caches without making any output")
    p.add_argument("--out", type=Path, help="require this new directory under pp/logs instead of auto naming")
    args = p.parse_args()
    try:
        lean_bin, env, cache_dirs, sources = preflight()
        if args.check:
            print(f"== P4 STAGE5AH PREFLIGHT PASS: {len(sources)} pinned modules; no Lean proof replay performed", flush=True)
        else:
            replay(fresh_output(args.out), lean_bin, env, cache_dirs, sources)
    except (ReplayError, OSError, ValueError, subprocess.SubprocessError) as exc:
        print(f"FAIL P4 REPLAY: {exc}", file=sys.stderr, flush=True)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
