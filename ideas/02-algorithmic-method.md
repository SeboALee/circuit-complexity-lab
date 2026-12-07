# Track A pick: Williams' algorithmic method

## Why this approach
Of the known programs, it is the one that (a) produced genuinely new lower bounds
in the last 15 years (NEXP ⊄ ACC0, then NQP ⊄ ACC0), (b) is not blocked by
relativization or algebrization in known uses, and (c) has concrete, well-posed next
steps. Honest framing: it does not give a path to P ≠ NP; it is where frontier
progress toward stronger circuit lower bounds actually happens.

## Barrier check
- **Relativization / algebrization:** avoided only *informally* per Williams
  ("Non-uniform ACC circuit lower bounds", §1): the SAT algorithms exploit circuit
  structure and break when oracles or algebraic extensions are added.
- **Natural proofs:** per Williams, the method violates *constructivity* (proof by
  contradiction through a time hierarchy theorem); he also notes it is unclear natural
  proofs even apply to ACC (little evidence ACC has pseudorandom functions).
  Caveat (Williams, STOC 2013, arXiv:1212.1891): NEXP ⊄ C is equivalent to having a
  constructive property useful against C, so these bounds are natural-like except
  for largeness. Any extension must re-check this.
- **Method-specific limit:** the conclusions are for huge classes (NEXP, NQP) and weak
  circuit classes. Getting P vs NP would need lower bounds for NP against general
  polynomial-size circuits, which requires dramatically faster algorithms than anyone
  has. So this is a *frontier* program, not a P vs NP route as it stands.

## Concrete open targets (from Tell's 2025 lecture notes; verify each)
1. Nontrivial SAT / CAPP algorithms for ACC0 ∘ THR or depth-2 threshold circuits of
   slightly superlinear size → new lower bounds against those classes.
2. Better connections between derandomization and general-circuit lower bounds.

## Status
Literature check started (Williams ICM survey; Tell 2025 notes; Murray–Williams 2018).
Next: read Tell lecture 11 open problems in full, then pick one target and check
which recent papers already attack it.
