# Clean-Room Replication Instructions — Eleven-Blindspot Strike

## Prerequisites
- `elan` with Lean toolchain `leanprover/lean4:v4.36.0` (automatically selected by `lean-toolchain`)
- Python 3.9+ (standard library only; zero third-party packages required)
- Optional: `tectonic` (to recompile `paper/main.tex`)

## Step-by-Step Verification

```bash
# 1. Clean build all 12 core modules + ElevenBlindspots + Challenge + Solution + VerifyAxioms
lake clean
lake build

# 2. Run strict axiom audit (must show strictly subsets of [propext, Classical.choice, Quot.sound])
lake env lean -DwarningAsError=true VerifyAxioms.lean

# 3. Independent kernel verification via leanchecker --fresh
lake env leanchecker --fresh ElevenBlindspots
lake env leanchecker --fresh Solution

# 4. Run AST-audited zero-float Python oracle + live sorry tamper rejection
python3 scripts/verify_eleven_blindspots.py --with-lean

# 5. Verify SHA-256 checksums
sha256sum -c CHECKSUMS.sha256
```

## Expected Outputs
- `lake build`: exit 0, zero warnings (`warningAsError = true`).
- `VerifyAxioms.lean`: 64 audited theorems, zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, zero custom axioms.
- `leanchecker --fresh`: exit 0 on both `ElevenBlindspots` and `Solution`.
- `scripts/verify_eleven_blindspots.py --with-lean`: prints `ELEVEN_BLINDSPOTS_FULL_ORACLE_AND_LEAN_VERIFICATION_PASS`.
