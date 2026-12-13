#!/usr/bin/env python3
"""Fast static and blueprint integrity checks for lean-thesis.

Checks run with Python stdlib only (no Lean or TeX toolchain required):
  1. Every .lean file under QuadraticOrder/ and ForMathlib/ is transitively
     imported by singular_moduli/QuadraticOrder.lean.
  2. No sorry, admit, axiom, unsafe, or implemented_by appears outside comments
     in singular_moduli/, and `native_decide` is quarantined to
     QuadraticOrder/Harness/Regression.lean.
  3. All .lean files under singular_moduli/ respect the 100-column limit.
  4. blueprint/src/macros/leandecls.tex is up to date with gen_leandecls.py
     and has zero missing declarations.
  5. Every \\uses{}, \\ref{}, and \\eqref{} target in blueprint/src/results/*.tex
     and content.tex resolves to a defined \\label{}, and no project tracker
     tokens leak into typeset blueprint prose.
"""

from __future__ import annotations

import re
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
LEAN_ROOT = REPO_ROOT / "singular_moduli"
IMPORT_ROOT = LEAN_ROOT / "QuadraticOrder.lean"
REGRESSION_FILE = LEAN_ROOT / "QuadraticOrder" / "Harness" / "Regression.lean"
BLUEPRINT_DIR = REPO_ROOT / "blueprint"
BLUEPRINT_SRC = BLUEPRINT_DIR / "src"
LEANDECLS_TEX = BLUEPRINT_SRC / "macros" / "leandecls.tex"

sys.path.insert(0, str(BLUEPRINT_DIR))
import gen_leandecls  # noqa: E402


def strip_lean_comments(src: str) -> str:
    """Remove nested /- ... -/ block comments (preserving newlines) and -- line comments."""
    out: list[str] = []
    i = 0
    depth = 0
    n = len(src)
    while i < n:
        if src[i : i + 2] == "/-":
            depth += 1
            i += 2
        elif src[i : i + 2] == "-/" and depth > 0:
            depth -= 1
            i += 2
        elif depth == 0:
            out.append(src[i])
            i += 1
        else:
            if src[i] == "\n":
                out.append("\n")
            i += 1
    return re.sub(r"--[^\n]*", "", "".join(out))


def check_imports() -> list[str]:
    errors: list[str] = []
    all_lib_files = sorted(
        list((LEAN_ROOT / "QuadraticOrder").rglob("*.lean"))
        + list((LEAN_ROOT / "ForMathlib").rglob("*.lean"))
    )
    visited: set[Path] = set()
    queue: list[Path] = [IMPORT_ROOT]
    while queue:
        cur = queue.pop(0)
        if cur in visited or not cur.is_file():
            continue
        visited.add(cur)
        src = strip_lean_comments(cur.read_text(encoding="utf-8"))
        for m in re.finditer(r"^\s*import\s+([A-Za-z0-9_.]+)", src, re.M):
            mod = m.group(1)
            candidate = LEAN_ROOT / (mod.replace(".", "/") + ".lean")
            if candidate.is_file() and candidate not in visited:
                queue.append(candidate)

    unimported = [p.relative_to(REPO_ROOT) for p in all_lib_files if p not in visited]
    if unimported:
        errors.append(
            "Unimported .lean files (not reachable from QuadraticOrder.lean): "
            + ", ".join(str(p) for p in unimported)
        )
    else:
        print(f"[ok] Import coverage: all {len(all_lib_files)} library files imported.")
    return errors


def check_lean_sources() -> list[str]:
    errors: list[str] = []
    # Skip the Lake build tree: after `lake exe cache get` it holds all of Mathlib and
    # the other dependencies, which are not this project's sources.
    lean_files = sorted(
        path for path in LEAN_ROOT.rglob("*.lean")
        if ".lake" not in path.relative_to(LEAN_ROOT).parts
    )
    for path in lean_files:
        rel = path.relative_to(REPO_ROOT)
        raw = path.read_text(encoding="utf-8")

        for lineno, line in enumerate(raw.splitlines(), 1):
            if len(line) > 100:
                errors.append(f"{rel}:{lineno}: line length {len(line)} > 100 columns")

        clean = strip_lean_comments(raw)
        for lineno, line in enumerate(clean.splitlines(), 1):
            if re.search(r"\b(sorry|admit|unsafe|implemented_by)\b", line):
                errors.append(f"{rel}:{lineno}: forbidden token in code: {line.strip()}")
            if re.match(
                r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable)\s+)*axiom\b",
                line,
            ):
                errors.append(f"{rel}:{lineno}: unexpected axiom declaration: {line.strip()}")
            if path != REGRESSION_FILE and re.search(r"\bnative_decide\b", line):
                errors.append(
                    f"{rel}:{lineno}: native_decide is only allowed in "
                    f"{REGRESSION_FILE.relative_to(REPO_ROOT)}"
                )

    if not errors:
        print(
            f"[ok] Lean source hygiene: {len(lean_files)} files checked "
            "(<=100 cols, 0 sorry/admit/axiom, native_decide quarantined)."
        )
    return errors


def check_leandecls_fresh() -> list[str]:
    errors: list[str] = []
    index = gen_leandecls.index_lean_sources()
    refs = gen_leandecls.referenced_decls()
    expected_lines = [
        "% AUTO-GENERATED by blueprint/gen_leandecls.py -- do not edit by hand.",
        "% Maps each \\lean{} declaration to its source URL on the GitHub mirror.",
        "\\begingroup",
        "\\catcode`\\_=12",
        "\\catcode`\\#=12",
    ]
    missing: list[str] = []
    for name in refs:
        hit = index.get(name)
        if hit is None:
            missing.append(name)
            expected_lines.append(f"% MISSING: {name}")
        else:
            rel, lineno = hit
            url = f"{gen_leandecls.REPO_URL}/{rel}#L{lineno}"
            expected_lines.append(
                "\\expandafter\\gdef\\csname leanurl@" + name + "\\endcsname{" + url + "}"
            )
    expected_lines.append("\\endgroup")
    expected = "\n".join(expected_lines) + "\n"

    if missing:
        errors.append("blueprint/gen_leandecls.py missing declarations: " + ", ".join(missing))
    actual = LEANDECLS_TEX.read_text(encoding="utf-8") if LEANDECLS_TEX.is_file() else ""
    if actual != expected:
        errors.append(
            "blueprint/src/macros/leandecls.tex is stale; run "
            "`cd blueprint && python3 gen_leandecls.py`"
        )
    if not errors:
        print(f"[ok] Blueprint leandecls.tex: {len(refs)} declarations resolved and up to date.")
    return errors


def check_blueprint_tex() -> list[str]:
    errors: list[str] = []
    all_tex = sorted(BLUEPRINT_SRC.rglob("*.tex"))
    labels: set[str] = set()
    for tex in all_tex:
        clean = re.sub(r"(?<!\\)%[^\n]*", "", tex.read_text(encoding="utf-8"))
        labels.update(re.findall(r"\\label\{([^}]+)\}", clean))

    checked_files = sorted((BLUEPRINT_SRC / "results").glob("*.tex")) + [
        BLUEPRINT_SRC / "content.tex"
    ]
    tracker_re = re.compile(r"\b(?:WP-[A-Z0-9]+|ERRATA|WORKPLAN|sorry|TODO|WIP|frozen)\b")

    for tex in checked_files:
        rel = tex.relative_to(REPO_ROOT)
        raw = tex.read_text(encoding="utf-8")
        clean = re.sub(r"(?<!\\)%[^\n]*", "", raw)

        for m in re.finditer(r"\\uses\{([^}]+)\}", clean):
            for target in [x.strip() for x in m.group(1).split(",") if x.strip()]:
                if target not in labels:
                    errors.append(f"{rel}: broken \\uses{{{target}}}")
        for m in re.finditer(r"\\(?:ref|eqref)\{([^}]+)\}", clean):
            target = m.group(1).strip()
            if target not in labels:
                errors.append(f"{rel}: broken \\ref{{{target}}}")
        for lineno, line in enumerate(raw.splitlines(), 1):
            no_comment = re.sub(r"(?<!\\)%.*$", "", line)
            m_tr = tracker_re.search(no_comment)
            if m_tr:
                errors.append(
                    f"{rel}:{lineno}: tracker token '{m_tr.group(0)}' in typeset blueprint text"
                )

    if not errors:
        print(
            f"[ok] Blueprint TeX integrity: {len(checked_files)} files checked "
            "(all \\uses/\\ref resolve, no tracker leakage)."
        )
    return errors


def main() -> int:
    errors: list[str] = []
    errors.extend(check_imports())
    errors.extend(check_lean_sources())
    errors.extend(check_leandecls_fresh())
    errors.extend(check_blueprint_tex())

    if errors:
        print("\nFAILED:", file=sys.stderr)
        for err in errors:
            print(f"  - {err}", file=sys.stderr)
        return 1
    print("\nALL REPO CHECKS PASSED")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
