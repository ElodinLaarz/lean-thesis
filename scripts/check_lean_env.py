#!/usr/bin/env python3
"""Kernel-level Lean environment regression checks.

Intended to run after `lake build` in `singular_moduli/`:
  1. Verifies that every `\\lean{...}` declaration referenced in
     `blueprint/src/results/*.tex` actually exists in the compiled Lean
     environment (mirrors `leanblueprint checkdecls`).
  2. Runs an exhaustive axiom & sorry audit across every theorem and axiom
     defined in `QuadraticOrder.*` (excluding `QuadraticOrder.Harness.*`) and
     `ForMathlib.*`, ensuring only `[propext, Classical.choice, Quot.sound]`
     are used.
"""

from __future__ import annotations

import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
LEAN_DIR = REPO_ROOT / "singular_moduli"
RESULTS_DIR = REPO_ROOT / "blueprint" / "src" / "results"


def collect_blueprint_decls() -> list[str]:
    names: list[str] = []
    seen: set[str] = set()
    for tex in sorted(RESULTS_DIR.glob("*.tex")):
        for m in re.finditer(r"\\lean\{([^}]*)\}", tex.read_text(encoding="utf-8")):
            for item in m.group(1).split(","):
                name = item.strip()
                if name and name not in seen:
                    seen.add(name)
                    names.append(name)
    return names


def lean_name_expr(dotted: str) -> str:
    expr = "Lean.Name.anonymous"
    for part in dotted.split("."):
        escaped = part.replace("\\", "\\\\").replace('"', '\\"')
        expr = f'(Lean.Name.str {expr} "{escaped}")'
    return expr


def build_check_script(decls: list[str]) -> str:
    decl_list = ",\n    ".join(lean_name_expr(d) for d in decls)
    return f"""import Lean
import QuadraticOrder

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let decls : List Name := [
    {decl_list}
  ]
  let mut missing : Array Name := #[]
  for d in decls do
    if !env.contains d then
      logError m!"Blueprint declaration not found in Lean environment: {{d}}"
      missing := missing.push d

  let mut checked : Nat := 0
  let mut badCount : Nat := 0
  let targets : Array (Name × Name × Bool) :=
    env.constants.fold (init := #[]) fun acc name cinfo =>
      match env.getModuleIdxFor? name with
      | none => acc
      | some modIdx =>
        let modName := env.header.moduleNames[modIdx.toNat]!
        let s := modName.toString
        let isTarget :=
          (s.startsWith "QuadraticOrder" && !s.startsWith "QuadraticOrder.Harness") ||
          s.startsWith "ForMathlib"
        if !isTarget then acc
        else match cinfo with
          | .thmInfo _ => acc.push (name, modName, false)
          | .axiomInfo _ => acc.push (name, modName, true)
          | _ => acc

  for (name, modName, isAxiom) in targets do
    if isAxiom then
      logError m!"Unexpected axiom {{name}} in {{modName}}"
      badCount := badCount + 1
    else
      let axioms ← collectAxioms name
      let bad := axioms.filter fun a => !allowed.contains a
      checked := checked + 1
      unless bad.isEmpty do
        logError m!"{{name}} ({{modName}}) depends on non-standard axioms: {{bad.toList}}"
        badCount := badCount + 1

  if !missing.isEmpty then
    throwError m!"{{missing.size}} blueprint declaration(s) missing from Lean environment"
  if badCount > 0 then
    throwError m!"Full-library axiom audit failed on {{badCount}} declaration(s)"
  logInfo m!"Blueprint checkdecls passed ({{decls.length}} declarations verified)."
  logInfo m!"Full-library axiom audit passed ({{checked}} theorems checked, 0 sorries/non-standard axioms)."
"""


def main() -> int:
    decls = collect_blueprint_decls()
    if not decls:
        print("ERROR: found no \\lean{} declarations in blueprint/src/results/*.tex", file=sys.stderr)
        return 1

    lean_src = build_check_script(decls)
    tmp_path: str | None = None
    try:
        with tempfile.NamedTemporaryFile(
            mode="w", suffix=".lean", encoding="utf-8", delete=False
        ) as f:
            f.write(lean_src)
            tmp_path = f.name

        proc = subprocess.run(
            ["lake", "env", "lean", tmp_path],
            cwd=LEAN_DIR,
            text=True,
            capture_output=True,
        )
        if proc.stdout:
            print(proc.stdout, end="")
        if proc.stderr:
            print(proc.stderr, end="", file=sys.stderr)
        return proc.returncode
    finally:
        if tmp_path and os.path.exists(tmp_path):
            os.unlink(tmp_path)


if __name__ == "__main__":
    raise SystemExit(main())
