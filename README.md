# Game Theory Pack

Programs and Lean proofs that accompany five papers on finite games by Jaakko Kulhia and Jari
Kuikanmäki, each in a folder of its own.

| Folder | Paper | Results verified in Lean |
|---|---|---|
| [`von_neumann`](von_neumann) | *Solutions to Twenty-Eight Problems on von Neumann Poker* | all 79 |
| [`kuhn`](kuhn) | *Kuhn Poker with n Cards and Any Bet Size: The Value and Optimal Play Without Randomisation* | 27 of 29; Conjectures 28 and 29 are open |
| [`kuhn_randomisation`](kuhn_randomisation) | *Kuhn Poker with n Cards: Optimal Play with Limited and Imperfect Randomisation* | all 13 |
| [`auctions`](auctions) | *Equilibria of Discrete First-Price and All-Pay Auctions and Their Continuous Benchmarks* | 19 of 20; Remark 18 explains a result heuristically |
| [`war`](war) | *Equilibria of the Finite War of Attrition* | 14 of 15; Remark 6 explains an observation, in part heuristically |

Each paper marks every verified result with the name of its Lean declaration and lists these
results, with their declarations, before its references.

## What a folder holds

- the programs of the paper, which compute or check its numbers and the computer-assisted steps of
  its proofs, with the stored output of the runs reported in the paper;
- `README.md`, which lists the programs and says how to run them;
- `lean/`, a Lean 4 project with the proofs; its `README.md` lists the results with their
  declarations and says where the formalisation differs from the paper.

## Checking the proofs

Each `lean/` folder is a separate Lake project, with Lean `v4.37.0-rc1` and Mathlib at commit
`31ce06ea`, fixed by its `lean-toolchain` and `lake-manifest.json`. Install Lean with
[elan](https://github.com/leanprover/elan), then, in the folder:

```bash
cd kuhn/lean   # or the lean folder of another paper
lake exe cache get        # download the compiled Mathlib
lake build                # checks the proofs of the library
lake env lean Verify.lean # prints the statements and the axioms used
```

In `von_neumann` and `kuhn` a few files of checks are not part of the build; they are run by hand,
as the project's `README.md` says. The five projects are taken from one formalisation, whose library
is called `KuhnLean`; each holds the files of it that its paper needs, and the library keeps its
name in all five. The paper of `kuhn_randomisation` builds on that of `kuhn`, and its project holds
the 34 files of the `kuhn` project that it uses, unchanged; no other file is in two projects.
`Verify.lean` prints the statement of every declaration that the paper names and the axioms used by
these and by the other main declarations of the project. Every line of axioms reads `[propext,
Classical.choice, Quot.sound]`, the standard axioms of Lean and Mathlib, or names only some of them;
no line shows `sorryAx`, and no proof uses `native_decide`.

The war project has four files that take about 5 GB of memory each to build; its README says how
to build them one at a time.
