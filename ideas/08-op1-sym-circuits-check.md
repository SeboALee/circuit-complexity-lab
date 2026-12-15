# 08 — Track A: barrier + literature check of Tell OP1 (NP vs constant-depth linear-size SYM circuits)

Status: **DEPRIORITIZED 2026-12-14; barrier check INCOMPLETE** (algebrization not analysed, natural proofs not
resolved — see below; deprioritizing is not a cleared barrier check) — the NP version sits inside the superlinear general-circuit lower bound
problem (see L1 below), which our tools cannot reach. Not a dead end in the barrier sense: no barrier result we
found rules it out. Nothing here bears on P vs NP beyond context.

## Statement (exact wording, re-read 2026-12-14)
Source: R. Tell, *Algorithmic Approaches to Lower Bounds*, Fall 2025, lecture 11 PDF
(https://www.cs.toronto.edu/~roei/2025%20alg%20lbs/lecture%2011.pdf, read via Firecrawl PDF parser):
> **Open Problem 1.** Prove that there's a problem in NP that is hard for SYM circuits of constant depth and
> linear size O(n).

Context in the same notes: "LTF circuits of size n^{1+exp(−d)} are strong enough to simulate SYM circuits of
arbitrary linear size O(n), and – amazingly – we don't know any lower bounds for the latter." SYM = gates computing
any symmetric function of their inputs. Remark 3 there: "We know very little about SYM circuits."

**Ambiguity: size = wires or gates?** The notes measure LTF size in wires; for SYM they say only "size". The
simulation sentence suggests wires (a single SYM gate of fan-in n, which a gate count would allow n of, is not
obviously simulable with n^{1+ε} LTF wires). This file treats both readings and says which one each claim is about.

## Lemma L1 (our observation; elementary; reviewed below)
*Every symmetric function of k bits has a B2 (fan-in-2, all 16 gate types) circuit with at most 11k + 5 gates.
Hence a SYM circuit (any depth) with w wires and g gates has a B2 circuit with at most 11w + 5g gates
(≤ 16w when every gate has fan-in ≥ 1; fan-in-0 SYM gates are constants and can be propagated away first,
so w.l.o.g. g ≤ w).*
Proof: Hamming weight by a carry-save adder network — each full adder (5 gates) turns three bits of one weight into
one bit of that weight and one of the next (removing one bit); a half adder (2 gates) turns two bits into one of
that weight and one of the next (removing none), and is used at most once per column. If F bits remain at the end
(one per weight, F = m = bitlength(k)), there were k − F full adders and ≤ F half adders: ≤ 5(k − F) + 2F ≤ 5k
gates. Then h(count) by a multiplexer tree over h's table on {0,…,2^m − 1} (entries > k set to 0):
2^m − 1 ≤ 2k − 1 muxes of 3 gates, plus ≤ 2 constant gates; total ≤ 11k − 1 (11k + 5 below is slack).
(Count corrected after the adversarial review: the first draft ignored half adders.) Composing gate by gate gives
the circuit bound (each SYM gate's inputs are wires already computed).
A much sharper bound is published: Demenkov–Kojevnikov–Kulikov–Yaroslavtsev, "New upper bounds on the Boolean
circuit complexity of symmetric functions", IPL 110(7), 2010 — 4.5n + o(n) for any symmetric function (abstract
text seen in a search excerpt of the authors' PDF; not read in full). We only need O(k).
**Finite check:** `sym_to_b2.py` builds the circuit as an explicit gate list and verifies it by exhaustive
evaluation: all 2^{k+1} symmetric functions for k ≤ 7, 200 random ones for each 8 ≤ k ≤ 14; all within 11k + 5
(results/sym_to_b2_check.txt). The reviewer additionally ran gate counts for k = 1..599 (all ≤ 11k + 5) and
random-input spot checks at k = 20, 33, 64, 100. The check covers a single SYM gate only, not the composition
step (which is immediate: B2 allows unbounded fan-out). Evidence for the construction, not a certificate for all k. No Lean (the lemma is
a textbook construction; a Lean proof would cost hours and remove little doubt).
Depth is not tracked by this construction (the script's adder order is sequential); a Wallace-tree arrangement gives O(log k) depth (standard; not
checked here), so constant-depth SYM circuits with O(n) wires become O(n)-size, O(log n)-depth B2 circuits.

## Consequences of L1
- **(C1, wires reading, NP):** OP1 is *implied by* "some NP language needs ω(n) B2 gates" (any depth). The best
  known explicit B2 bound is 3.1n − o(n) published (Li–Yang 2022, see ideas/01); 4n − O(log n) claimed in an
  unrefereed preprint (Mishra–Santhanam, ECCC TR26-260). So OP1-wires is a restricted (constant-depth)
  special case of the superlinear B2 lower bound problem.
  (Valiant's linear-size/log-depth problem is usually stated for multi-output functions; a version for a single-output
  NP language would imply OP1-wires, conditional on the unchecked O(log k)-depth claim; context: Golovnev–Kulikov–Williams, "Circuit Depth
  Reductions", ECCC TR18-192 / arXiv:1811.04828, excerpt only. Not used further.) It could be strictly easier because of the depth
  restriction, but no technique exploiting constant SYM depth is known to us.
- **(C2, wires reading, E^NP instead of NP):** if OpenAI's Oct 2026 preprint [OAI26] Corollary 1.4 holds as quoted
  in Bhattacharjee (below) — "a language in E^NP has no circuits of c·n·√log n fan-in-two gates" — then by L1 the
  same language needs more than (c/16)·n·√log n wires in SYM circuits of **any** depth. That would settle the E^NP
  analogue of OP1 (wires reading), conditional on an unrefereed AI-lab preprint we have not read ourselves — and Cor 1.4 would itself be the first
  superlinear general-circuit lower bound for E^NP, an extraordinary claim needing audit
  (OAI26's ETH refutation is in the tracker's "crowded, third-party replays exist" group; Cor 1.4 specifically
  not checked by us).
- **(C3, gates reading):** for **depth 2** the E^NP analogue is known: Tamaki, ECCC TR16-100 (abstract read): depth-2
  circuits with O(n²/log^b n) symmetric and linear threshold gates in total cannot compute an explicit function in
  E^NP (2^{O(n)}-time with an NP oracle). Exact quantifier on b (fixed vs. any constant b > 0; the abstract's SAT
  part says "for some constant b > 0") and any weight restriction on the threshold gates not recorded — read the paper
  before relying on it. Depth ≥ 3 with a linear number of SYM gates (possibly ~n² wires): no
  result found. With gates, L1 gives only O(n²) B2 gates, useless.
- **NP vs E^NP:** the algorithmic method (Williams) produces lower bounds for NEXP / E^NP / NQP-type classes, not
  NP. Even a fast #SAT algorithm for linear-wire SYM circuits would not by itself give OP1 as stated (NP).

## Literature found (2026-12-14)
1. Tell lecture 11 (above) — read.
2. Tamaki, ECCC TR16-100 (2016) — abstract read (C3).
3. D. Bhattacharjee, "Superlinear Wire Lower Bounds Toward P Versus NP", preprints.org, posted 5 Nov 2026, not
   peer reviewed, AI-assisted per its own statement. Abstract read: #SAT for circuits with s wires whose gates are
   arbitrary functions of ≤ s^{4/5} inputs or threshold/exact/modular/symmetric gates of any fan-in with weights of
   ≤ s^{2/3} bits, in time 2^{s − Ω(s/√log s)}-type bound [garbled in extraction], hence an E^NP language needs
   > c·N·√log N wires for such circuits. Rests on [OAI26, Theorem D.1]. Unaudited. For *unweighted* symmetric gates
   its conclusion would follow from OAI26 Cor 1.4 by L1 alone; the weighted and large-arbitrary-gate parts do not.
   Candidate Track B triage item (queued, low priority).
4. Demenkov–Kojevnikov–Kulikov–Yaroslavtsev IPL 2010 — search excerpt only (L1 sharper constant).
5. Sakai–Seto–Tamaki–Teruyama, "Bounded depth circuits with weighted symmetric gates: satisfiability, lower bounds
   and compression", MFCS 2016 / JCSS 105 (2019) 87–103 — only a page summary obtained; which sizes/depths/classes
   it covers is **unverified**. Must be read before any resumption of OP1 (it is the closest prior work found).
6. Chattopadhyay–Goyal–Pudlák–Thérien, "Lower bounds for circuits with MOD_m gates" (FOCS 2006) — search excerpt
   only: constant-depth CC[m] circuits need superlinear wires (for some function; details unverified). MOD gates are
   special SYM gates; does not cover general SYM.
7. B. Pago, "Optimal Lower Bounds for Symmetric Modular Circuits", arXiv:2604.04760 (ICALP 2026) — abstract read.
   "Symmetric" there means syntactically invariant under input permutations (a restriction on the circuit), not
   SYM gates. Not relevant to OP1; recorded so it is not re-checked.
8. arXiv:2612.00720 (Tomar) — already triaged (audits/tomar-kronecker-linear.md); its search snippet cites work on
   "depth-two circuits having nearly symmetric gates with unbounded fan-in"; depth 2 only.

## Barrier check (rule 3)
- **Relativization / algebrization.** OP1 is a non-uniform lower bound for an explicit NP language. Relativization
  bites through the uniform side: if there is an oracle A with NP^A ⊆ SIZE^A(O(n)) (oracle gates allowed), no
  relativizing proof of OP1 exists. An oracle under which a *larger* class (e.g. P^NP, as Wilson 1985 is often cited — **unverified here**) has
  linear-size oracle circuits would give this directly, since oracle B2 circuits are a special case of oracle SYM
  circuits; so if that oracle exists, OP1 needs non-relativizing techniques. Check Wilson's exact statement before
  relying on this. (First draft had this backwards.) Algebrization: not analysed (Aaronson–Wigderson not re-read). Open items if resumed.
- **Natural proofs.** Razborov–Rudich applies only if the circuit class can compute pseudorandom functions of the
  required (exponential) security. By L1 the class sits inside linear-size B2 circuits; whether linear-size
  (constant-depth SYM) circuits compute such PRFs is unknown to us — no source read today either way. So RR is
  **not shown** to apply; we do not claim it is avoided.
- **Method-specific no-go results.** (a) Random restrictions: SYM gates of large fan-in do not simplify, and Tell's
  Theorem 5 (Chen–Tell 2019, hardness magnification for LTF circuits with n^{1+c^{−d}} wires) puts this regime next
  to the magnification frontier, where the locality barrier applies (DEAD_ENDS.md, 2026-12-06 entry) — our interpretation, not checked against
  Chen–Hirahara–Oliveira–Pich–Rajgopal–Santhanam.
  (b) Gate elimination: capped at cn (DEAD_ENDS.md); cannot give "for every c". (c) Algorithmic method: yields
  E^NP/NEXP targets, not NP (above). (d) Our SAT/Lean tools give exact values for fixed small n only; OP1 is an
  asymptotic "ω(n) for every constant depth" statement — no finite sub-question found that would move it.

## Decision
Deprioritized. OP1 (NP) is a restricted case of superlinear lower bounds for general circuits, a known hard core;
its E^NP analogue is either known (depth 2, gates) or would follow from OAI26 via L1 (wires, any depth). No tool of
ours gives leverage. Useful by-product: L1 makes precise that "linear-wire SYM lower bounds" are no harder than
superlinear B2 lower bounds — worth knowing when auditing AI-lab wire-bound claims (e.g. Bhattacharjee).

## Adversarial review (rule 5)
Subagent pass 2026-12-14: no Critical. High: L1 adder count ignored half adders (fixed; bound still holds).
Medium: loose mux count; Valiant implication type mismatch (multi- vs single-output); outdated best-B2 bound;
relativization paragraph backwards; barrier check incomplete — all fixed above. Low: fan-in-0 caveat, Tamaki
quantifiers, OAI26 extraordinariness, locality-barrier labelling, depth/finite-check scope — all fixed above.
