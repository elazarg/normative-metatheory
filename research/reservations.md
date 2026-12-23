# Reservations and reports

The [treasurer's problem](../theory/connections.md#one-case-with-two-explanations) starts with two possible records and one release profile. We now allow several records, creditors with different powers of release and reports that overlap. The main distinction is between replacing full information and replacing another imperfect report.

## One budget for a whole report

Use the [increasing explanations](../theory/recovery.md#bounds-on-changes-in-claim-identity) for one release profile. Write $P$ for the finite ordered family of records, $I$ for the full record, $A(s)$ for the set of claims present at $s$ and $f(s)$ for its known cardinality. There are $n=f(I)$ unit claims and no other constraints linking their triggers. Let $K$ be a nonempty set of records left open by a report. Reserve a unit per named claim with no reuse and allow unused reservations.

Once the explanation $A$ is fixed the least budget is $b_A(K)=|\bigcup_{s\in K}A(s)|$. If reservations can wait for the actual record, the least sufficient budget is $\max_{s\in K} f(s)$. How large can the difference be?

**Upper endpoint.** Maximize $\sum_{s\in K}g_s(I)$ subject to the following conditions on nonnegative integer tables on $P$.

1. Each $g_s$ is increasing and $g_s(s)=g_s(I)$.
2. $f-\sum_{s\in K}g_s$ is nonnegative and increasing.

The optimum is exactly $\max_A b_A(K)$. In any explanation, assign each claim in the union to one record in $K$ where it occurs. Count the claims in group $s$ present at each record to get $g_s$. The unassigned claims give the residual table. Conversely realize the tables and the residual on disjoint sets of labels, using initial segments of the proper lengths. Every label of group $s$ occurs at $s$. Thus the union reaches at least the objective, proving equality. With two records the [path formula](../theory/connections.md#the-cost-of-acting-before-the-file-is-known) eliminates the unknown tables.

**No gaps.** Every integer between $\max_{s\in K}f(s)$ and this optimum occurs. The same operation shows why all lower endpoints can be attained simultaneously. Start with an explanation attaining the maximum for $K$. A claim has an upper set of records on which it occurs. Replace any two incomparable upper sets $U,V$ by $U\cup V,U\cap V$. Both new patterns contain $I$, omit the empty record and preserve every count because the two indicators have the same sum. For any report the number of these two patterns meeting it stays unchanged or falls by one. The sum of squared pattern sizes increases by $2|U\setminus V||V\setminus U|$, so replacement eventually stops. The resulting patterns are nested. At each record the live claims are then an initial segment in order of decreasing pattern size. The union over any report has its minimum size. The bound of one per step proves the assertion for $K$.

For a fixed channel the least budget available before seeing the report is the largest of the budgets of its nonempty cells. The largest possible such budget over explanations is the maximum of their separate upper endpoints. Indeed two maxima commute. The same replacement proof gives all intermediate values of the largest budget. It need not realize each cell's upper endpoint together. With three singleton records of count one and a full count of two, any pair may require two reservations. Three pair reports cannot all require two in one explanation.

[Lean proves the upper endpoint](../Normative/Reservations.lean) in `Recovery.budget_at_least_iff`. The [interval proof](../Normative/BudgetInterval.lean) uses a different decreasing quantity. Sum the union sizes over all subfiles. No term increases and the two records witnessing incomparability have a strictly smaller union. Theorem `budget_intermediate` covers the largest budget across a finite family of reports, and `budget_iff` gives the exact interval for a single report.

## Creditors with different powers

Allow all release experiments. [Inversion](../theory/recovery.md#identification-by-release) supplies counts $f_L$ for each release profile $L$. Name claims separately within profiles. The possible assignments in different profiles are independent and their costs add. For a fixed report the endpoints above add, and all intermediate totals occur. In particular the smallest possible advance budget for $K$ is $\sum_L\max_{s\in K} f_L(s)$. The least budget if the exact record will arrive before reservation is $\max_{s\in K}\sum_L f_L(s)$. These can differ even when each profile is identified perfectly.

For example one claimant can be released by East and another by West. The letter establishes only the first, the minutes only the second, and both together establish both. The profile counts determine the entire assignment. One unit suffices for either singleton record, yet two named reservations are needed if the treasurer cannot tell them apart.

Write $d_L$ for the directed path distance in profile $L$. Compare two preorders on records.

| Relation | Meaning |
|---|---|
| $s\preceq_f t$ iff $f_L(s)\le f_L(t)$ for all $L$ | Inclusion is possible, simultaneously for all such comparisons, using initial segments in every profile. |
| $s\preceq_{\ast} t$ iff $d_L(s,t)=0$ for all $L$ | Inclusion is forced in every explanation by the sharp path bounds. |

The second relation implies the first. Both are preorders since they describe inclusion in one assignment or in every assignment. Compare menus of all named plans, without a fixed budget. The designer sees the explanation, then chooses one preorder on plans per report. By the [alignment test](../theory/alignment.md#one-objective-for-several-situations), the permissible plans must be nested within each cell, equivalently the live sets must be nested in the reverse order.

* **Some** explanation permits such a design iff every report cell is a chain for $\preceq_f$. Necessity uses componentwise cardinalities. The initial segments give sufficiency simultaneously.
* **Every** explanation permits its own design iff every cell is a chain for $\preceq_{\ast}$. If the vectors of counts cross, neither inclusion can ever hold. Otherwise orient them in nondecreasing order. A failure of forced inclusion gives an explanation with a loss in that direction. Reverse inclusion is impossible in that explanation, by counting even when the totals are equal. The converse is immediate.

[Lean proofs for multiple profiles](../Normative/Profiles.lean) give the exact interval in `Profiles.budget_iff` and the chain criteria in `some_iff` and `every_iff`.

In each problem the minimum number of messages when the sender knows the record but must send before the menu arrives is the **width of the corresponding order after identifying ties**. Take a minimum chain partition and send the chain. Conversely even overlapping messages give a chain cover, from which one can select a chain for each class. This is [Dilworth's theorem](https://people.math.gatech.edu/~trotter/book.pdf#page=129) applied twice. With one profile the first width is always one. The second can be arbitrarily large. Give $k$ incomparable singleton records count one, the full record count two and the empty record count zero. Each pair can receive different claims, so the second width is $k$ even with just two claims. **Each individual explanation needs at most two messages**, but a channel selected in advance to work for all explanations needs $k$.

## Replacing another imperfect report

Consider a general task, a fixed set $L(s)$ of acceptable acts per situation. A channel gives each situation one or more possible reports. Ask whether a policy exists on a finite file $F$ with a common menu $M$. The actor sees the report and menu, and the policy must work on every compatible situation in $F$. A report can leave a set $K$ **together** if all members can produce it.

Call a finite nonempty $K$ **essential** for $L$ if each $s\in K$ rules out an act accepted by every other member. Equivalently no row can be dropped without enlarging the intersection of acceptable sets. This describes which sets can be minimal obstructions after a suitable menu restriction, apart from singletons that fail only on the empty menu.

**Replacement theorem.** Channel $D$ can be replaced by $C$ without losing any successful file and menu iff every essential set left together by $C$ can also occur together under $D$.

**Proof.** If $C$ fails, some report has no common response in the file. An empty menu or a single impossible situation defeats both channels. Otherwise take an inclusion-minimal obstruction within the report. Removing a situation leaves an act on the menu that works throughout the remainder. The removed situation must reject it. Thus the obstruction is essential, so it is together under $D$ and $D$ fails too.

Conversely use the essential set itself as the file. Offer one witnessing act per member. No act works throughout the set, but every proper subset has a common choice. Leaving the set together under $C$ alone separates the channels. $\square$

This connects two [chapter 4](../theory/realization.md#overlapping-reports) results. For deterministic views it suffices to check incomparable pairs. Every essential set of size at least two consists of pairwise incomparable rows and equalities of reports are transitive. For arbitrary channels, comparison with **full information** still uses only pairs since full information never leaves a distinct pair together. For two overlapping channels one can need larger sets.

**For named plans** a record rules out a plan that covers all the other records exactly when it has a claim absent everywhere else in $K$. Omit that claim alone to construct the plan. Thus a set is essential exactly when each member has such a claim. Three records requiring one distinct claim each illustrate the difference. One channel leaves any pair together but never the triple, a second leaves all three together. Offer the three two-claim plans. Both channels group the same pairs, but only the first supports a policy. [Lean checks the general theorem](../Normative/ReportChoice.lean) and [the characterization by claims](../Normative/ClaimChoice.lean).

**Testing replacement from counts alone.** In one profile, $K$ is essential in some explanation iff there is an increasing binary table $u_s$ on $P$ for each $s\in K$, equal to one at $s$ and zero on $K\setminus\lbrace s\rbrace$, such that $f-\sum_s u_s$ is nonnegative and increasing. Necessity removes one distinct witnessing claim per member. Conversely make precisely these claims and realize the residual by initial segments. With multiple profiles assign each witness to one profile and check the residuals separately. To guarantee replacement in **every** explanation, check the together condition on exactly the sets passing this feasibility test. If one set fails the comparison, its witnessing explanation and separating menu suffice.

The Lean theorems [`Recovery.replacement_iff`](../Normative/Reservations.lean) and [`Profiles.replacement_iff`](../Normative/Profiles.lean) give the two tests from counts. A private claim must be absent at every other record in the file, including those assigned to other profiles.

### How many acts does a separation need?

An office wants to test a new report against the old one. It can afford to try menus with at most $k$ acts. How many situations must a test cover? Keep the acceptable acts $L(s)$ fixed. A **separation** is a file and a menu on which the old channel $D$ admits a policy and the new channel $C$ does not.

**Bounded replacement.** For menus of at most $k$ acts and arbitrary files, $C$ preserves every success of $D$ iff every nonempty essential set of at most $k$ situations left together by $C$ is also left together by $D$. The smallest finite separating menu and the smallest finite separating file have equal size whenever either exists.

**Proof.** Start with any separation in which the file or the menu is finite. Pick a failing new report. If the file is finite, keep all rows behind that report. Otherwise keep one rejecting row behind it per offered act. Either way we have a finite obstruction. The menu must be nonempty since the old channel supplies a report at each situation and admits a policy.

Minimize the obstruction by inclusion. For each remaining row choose a menu act that works after removing it. The removed row rejects this act and every other remaining row accepts it. Thus the rows form an essential set and the chosen acts are distinct. No old report can leave these rows together, since the original policy would then supply a common act. Each old report therefore misses a row and can use its chosen act. The new report still fails. This gives a separation **inside the original file and menu**, with equally many rows and acts.

Conversely, given any essential set distinguishing the channels in this direction, take it as the file and offer one witnessing act per row. The same argument separates the channels. $\square$

For named reservations, the least size is therefore the size of a smallest distinguishing set in which every record has a private claim. In the three-record example above, two-act menus cannot expose the loss even on larger files if the two channels agree on every pair.

[Lean proofs](../Normative/ReportChoice.lean) of `Channel.Solves.separating_subsets`, `Channel.substitutes_bounded_iff` and `Channel.separation_size_iff`.

**Why hold permissions fixed?** Four districts share one team per pair of districts. A team originally serves its two home districts. On a call from either, the dispatcher may receive that team's call sign. A change removes the call sign and adds one district to each team's service area.

| Team | AB | AC | AD | BC | BD | CD |
|---|---|---|---|---|---|---|
| Added district | D | B | C | D | C | A |

Every district gains teams. Yet the smallest separating file has **four districts** and the smallest separating menu has **six teams**. On all four districts, the original report AB forces the choice of AB, the only team originally covering both A and B. The same holds for every pair. Offering all six teams suffices under the original rule. Without a signal the dispatcher needs a team covering all four districts and none does.

To see minimality, on any smaller file the original policy still needs the team for every pair present. On two districts that team still works. On three, one of the required teams now covers the triple. For ABC, ABD, ACD and BCD take AC, AB, AD and BC respectively. On a singleton every old choice remains available. This exhausts the possible losses. The [executable example](https://github.com/formal-law/hereby/tree/e72a0a401b9c54c1598ec3109d67cbf283dfbbe3/experiments/preservation) also checks all 1,024 file and menu combinations.

## Arbitrary files and actual choice

Return to fixed permissions and allow both file and menu to be infinite. A minimal failing subfile need no longer exist. Instead we can offer every act outside the common intersection.

Write $C(A)=\bigcap_{s\in A}L(s)$ for the **common acts** on $A$. Write $D_j$ for an old report cell. A new channel $K$ can replace $D$ on every file and menu iff every nonempty $A$ left together by $K$ admits an old report $j$ with

$$
A\cap D_j\ne\varnothing,\qquad C(A\cap D_j)=C(A).
$$

If the test fails, take $A$ as the file and offer all acts outside $C(A)$. Every old report still possible offers a common act from that menu. The new report covering $A$ fails. Conversely apply the test to the part of the file behind each new report. An act supplied by the old policy at the indicated report works throughout that part.

**Against full information** the old report picks a single row. The following three conditions are therefore equivalent.

1. The channel matches full information on every file and menu.
2. Within each report, every nonempty subfamily of permission sets has a **least** member under inclusion.
3. The channel admits [aligned priorities](alignment.md#choosing-after-the-menu-is-known) with at least one maximal act on **every** nonempty menu.

For the last equivalence, condition 2 implies nesting by considering pairs. Use the violation ranking. On a given menu restrict attention to rows for which compliance is feasible. If any remain, choose a menu act from the least permission set. It works on all those rows and hence is maximal. If none remain, every menu act is maximal. Conversely, when full information works on a nonempty file, the menu is nonempty and every remaining row admits compliance. Choose a maximal act at each report. Alignment guarantees success.

For example, take $L(n)=\lbrace x\in\mathbb N\mid x\ge n\rbrace$ with a blank report. Every finite file has a most demanding row and aligned priorities exist. On the entire file with menu $\mathbb N$, full information works but no common act exists. Every aligned ranking must put $n+1$ strictly above $n$ for every $n$.

[Lean proofs](../Normative/ReportChoice.lean) of `Channel.substitutes_all_iff`, `substitutes_id_iff_least` and `substitutes_id_iff_attained`.

[Priorities and identity](../theory/connections.md#when-priority-rules-can-replace-information) · [Changing the acts during inquiry](inquiry.md#comparison-when-inquiry-changes-the-options) · [Research index](README.md)
