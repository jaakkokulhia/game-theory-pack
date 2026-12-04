# Game Theory Pack

Programs and Lean proofs that accompany papers on finite games. At present the repository holds one
paper, in the folder [`von_neumann`](von_neumann): *Solutions to Twenty-Eight Problems on von
Neumann Poker*, by Jaakko Kulhia and Jari Kuikanmäki. Every theorem, lemma, proposition and
corollary of the paper, 79 in all, is verified in Lean; the paper marks each with the name of its
Lean declaration and lists them, with their declarations, before its references.

## What the folder holds

- `sources/`, the programs of the paper, which compute or check its numbers and the
  computer-assisted steps of its proofs, with the stored output of the runs reported in the paper;
- `README.md`, which lists the programs, says how to run them and gives the numbers that the
  results of the earlier papers have in this one;
- `lean/`, a Lean 4 project with the proofs; its `README.md` lists the results with their
  declarations and says where the formalisation differs from the paper.

## Checking the proofs

The folder `von_neumann/lean` is a Lake project, with Lean `v4.37.0-rc1` and Mathlib at commit
`31ce06ea`, fixed by its `lean-toolchain` and `lake-manifest.json`. Install Lean with
[elan](https://github.com/leanprover/elan), then:

```bash
cd von_neumann/lean
lake exe cache get        # download the compiled Mathlib
lake build                # checks the proofs of the library
lake env lean Verify.lean # prints the statements and the axioms used
```

Ten files of checks are not part of the build; they are run by hand, as `lean/README.md` says. The
project is taken from a larger formalisation, whose library is called `KuhnLean`; it holds the files
of it that the paper needs, and the library keeps its name. `Verify.lean` prints the statement of
every declaration that the paper names and the axioms used by these and by the other main
declarations of the project. Every line of axioms reads `[propext, Classical.choice, Quot.sound]`,
the standard axioms of Lean and Mathlib, or names only some of them; no line shows `sorryAx`, and
no proof uses `native_decide`.
