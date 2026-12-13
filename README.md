# OPB 47 — Following a slowly driven quantum eigenspace

All six declarations in `submission/Solution.lean` compile with Lean 4.35.0. Their combined weight is **100/100**, corresponding to **L4** under the task rubric. This is the result of local verification, not an official judge report.

| Declaration | Weight | Local check |
| --- | ---: | --- |
| `projection_geometry` | 8 | Passed |
| `kato_transport` | 12 | Passed |
| `reduced_resolvent` | 15 | Passed |
| `comparison_identity` | 20 | Passed |
| `quantitative_adiabatic` | 25 | Passed |
| `switching_adiabatic` | 20 | Passed |

The submission imports only `Model`. `axiom_check.txt` contains the build output, the six checked types, and each theorem's transitive axiom list. All six lists are `[propext, Classical.choice, Quot.sound]`. `Proof.md` explains the argument; `log.md` records the verification steps.

## Reproduce

Use a copy of the supplied Lean project with its pinned dependencies. Copy `submission/Solution.lean` into that project's root as `Solution.lean`, leaving `Model.lean` and `Challenge.lean` unchanged. Run the following from the project root with the pinned toolchain on `PATH`:

```sh
lean --version
lake build Solution
python3 - <<'PY' | lake env lean --stdin
import pathlib, re
challenge = pathlib.Path('Challenge.lean').read_text(encoding='utf-8')
solution = pathlib.Path('Solution.lean').read_text(encoding='utf-8')
heads = re.findall(r'^theorem (\w+) (.*?) :\n(.*?) := by', challenge, re.M | re.S)
assert len(heads) == 6
print('import Solution\nnoncomputable section\nopen Set MeasureTheory Adiabatic')
print('set_option linter.unusedVariables false')
for name, args, result in heads:
    assert f'theorem {name} {args} :\n{result} := by' in solution
    print(f'#check (@{name} : ∀ {args},\n{result})')
    print(f'#print axioms {name}')
PY
```

The script reads only the statement headers from `Challenge.lean`. Each type ascription checks the entire declaration, including the implicit dimension parameter. Only the `submission` directory is intended for judging.
