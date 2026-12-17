# What else follows from the proofs?

The question that led to the [inspection bound](recognition.md#counting-extra-silent-standards) was where the reconstruction proof uses the whole stock. A live grant lets **every** standard transmit. So a certified negative inspection tells us something about every possible source of the missing duty, even if we cannot identify the grant. One such inspection at the full founding basis can rule out all founders at once.

## Results obtained by reusing a proof step

| Starting point | Reusable step | Further result |
|---|---|---|
| [Recognition](../Normative/Recognition.lean) and [reconstruction](../Normative/Reconstruction.lean) | A continuation can certify a counted attempt. The union law needs authorization only on the two smaller bases. | [A lower bound from a partial binary matrix](recognition.md#counting-extra-silent-standards) and a family where the exact cost is Boolean rank, even with unavoidable rejection. |
| [Loss of claims](../Normative/Recovery.lean) | Number two increasing groups separately. Only the second group needs to fit at the target. | [Partial interval data](identification.md#partial-losses-into-one-target) have a simultaneous greatest completion when feasible. Two intervals suffice to witness failure. |
| [Comparison of reports](../Normative/ReportChoice.lean) | Offer every act outside the common intersection. This menu makes sense even when there is no minimal obstruction. | [Replacement on arbitrary files](reservations.md#arbitrary-files-and-actual-choice) and the exact extra condition on priorities for infinite menus. |
| [Common witnesses](../Normative/CommonWitness.lean) and [report families](../Normative/Policy.lean) | Turn a missing sample into a task by asking the witness to name one absent record. | [Coverage of small samples](hyperproperties.md#pooling-the-records-of-several-explanations) characterizes when separate witnesses imply a common one for all tasks with a given certificate bound. |
| [Release inversion](../Normative/Release.lean) and [isolating tests](../Normative/TestDesign.lean) | Invert on occupied prefixes only. Orient several signed differences against the same account. | [Adaptive testing](observations.md#choosing-the-next-test-from-earlier-answers) takes linear worst-case cost at fixed positive demand. At sufficiently high demand every informative test can be forced on one path. |

The first four rows have Lean proofs. The application of the interval test to fractional weights is a paper corollary. The adaptive bounds have mathematical arguments and the nine-test optimum for the worked example has an exhaustive Python check.

## Next statements to formalize

These are proof sketches. The first two give finite certificates without assuming that the entire system is finite.

### One positive observation and finitely many denials

Can an infinite body of evidence against a fixed scheme always be reduced to a finite contradiction? In [`Scheme.Excluded`](../Normative/Explanation.lean) only the two inertia rules can have infinitely many premises.

**Proposed theorem.** Assume each possible edge has finitely many eligible grants and each required positive observation has finitely many candidate witnesses. If the data are inconsistent, one positive observation and a finite subset of the denials are already inconsistent. The sets of situations, events and standards can all be infinite.

First prove **finite support for exclusion**. Every derivation excluding $(s,n)$ still goes through on finitely many of the denials. A veto uses one denial. A stock implication reuses the support of its premise. At an inertia step take the union of the supports for the transferred exclusion and for the exclusions of all eligible grants. Exclusion is monotone in the denials. Now apply `Scheme.exists_iff` and union the supports over all witnesses to one failed positive test.

Both finiteness assumptions matter. A prohibition with infinitely many alternative witnesses can survive every finite set of denials of their presence. For the other assumption, require a duty live at the child, deny it at the parent and deny the presence of each of infinitely many alternative grants there. Every finite fragment permits a grant, but the complete denials force rejection and hence inertia. Use one edge, a duty distinct from the grants and no extra stock implications.

### What is the smallest menu that separates two reports?

Fix the permissible acts $L$ and two channels $K,D$. Allow arbitrary files but at most $k$ acts on the menu. Then $K$ can replace $D$ iff every nonempty [essential set](reservations.md#replacing-another-imperfect-report) of at most $k$ rows left together by $K$ is left together by $D$.

For a failing report, keep one rejecting row per menu act, then minimize that finite subfile as in [`Channel.Solves.transfer`](../Normative/ReportChoice.lean). An empty menu on a nonempty file defeats both channels. In the other direction take just one separating act per essential row. They must be distinct. Thus the smallest separating menu and the smallest separating file have the same size whenever a finite separation exists. For [named reservations](../Normative/Reservations.lean) this is the minimum size of a set passing the private-claim test and separating the two channels.

### How many bits of conflict must an auditor keep?

[`Evidence.recover`](../Normative/Evidence.lean) uses two signs. Allow $r\ge 1$ possible verdicts. Report a verdict when the set of signs on maximal active grounds is a singleton. Otherwise report an open question. Keep the finite-ground assumption, and allow unrestricted signs and priorities including ties. For one hearing the least number of extra fixed-length bits needed to recover the set of raw signs is

$$
\left\lceil\log_2\max(2^{r-1},\,2^r-r)\right\rceil.
$$

A definite verdict allows every set containing that verdict. Rank a ground for it above all others. An open question allows the empty set and every set of size at least two. Tie the active grounds. These possibilities exhaust the two cases by existence of a maximal active ground whenever any are present. The largest class gives the lower bound and numbering each class separately attains it. With two verdicts the answer is one bit. With three or more it is already $r$ bits.

### Which endorsements remain optional?

[`History.least_compatible`](../Normative/PracticeImpact.lean) gives the least endorsement compatible with legal impact and practice. In a consistent instance there is also a **greatest compatible endorsement**. It contains exactly the view and duty pairs that can be endorsed in some explanation.

Apply the [single-premise implication test](information.md#bounds-and-implications) after substituting practice into [`Supports`](../Normative/MoralView.lean). Mark pairs forbidden by legal additions and removals at practiced occurrences. If a backward implication has a practiced premise and an unpracticed conclusion, forbid its premise too. Propagate these prohibitions against the remaining arrows. The complement satisfies every implication and contains all required pairs by consistency. This gives a uniqueness test by equality with the least endorsement. An intermediate set must still be closed under the arrows.

### Which masks must the recognition test try?

Order [rows](../Normative/RecognitionTest.lean) by entrywise inclusion. Every round of deletion leaves a **lower set**. Start with all rows. Restrict a surviving row, reuse its output allocation and masks, and observe that every moved or advanced row only shrinks. This proves the induction step.

For an event, collect the active bases whose residual changes. A legal mask must hit each of them. For deciding survival it suffices to try inclusion-minimal hitting sets. Shrinking a legal mask to one of these only shrinks its successor. For [constructing the charter](../Normative/Reconstruction.lean) keep the separate preference for the full mask whenever its successor survives. A permanent copy can authorize the step independently.

### How many shifts suffice to minimize all reservation budgets?

For a finite set of records $S$, replace the sum over all subfiles in [`Recovery.budget_intermediate`](../Normative/BudgetInterval.lean) by the **sum of pairwise excesses**

$$
\sum_{\lbrace s,t\rbrace\subseteq S,\ s\ne t}
\bigl(|A(s)\cup A(t)|-\max(f(s),f(t))\bigr).
$$

Every shift weakly decreases every summand. Selecting two names witnessing an incomparable pair strictly decreases that pair's summand. The initial sum therefore bounds the number of shifts until all sets on $S$ are nested. At that point every report on $S$ has minimum budget. Each individual budget fell by at most one per step. Consequently any integer statistic of these budgets that is monotone and 1-Lipschitz in the maximum norm also takes every intermediate value. This includes the second largest of at least two budgets. A sum of budgets can jump when several reports improve together.
