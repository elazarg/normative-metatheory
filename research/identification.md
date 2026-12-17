# Identifying claims from performance

The [model of claim recovery](../theory/recovery.md) fixes the hearing and release rules before inferring hidden claims. Here we vary the rules of evidence and the combinations of records and releases that can be inspected. We then consider the additional constraints imposed by requiring a single explanation to account for several comparisons at once.

## The effect of the evidence rule on identification

Fix a finite set of items $I$ and a finite set of potential claims $D$. Allow every admitted record $B\subseteq I$. Keep [warranted, recognized constitutive rulings](../theory/cases.md#effects-of-a-ruling), awarding exactly the affirmed claims. Vary only the grounds. Write $F(B)\subseteq D$ for the result.

| Allowed grounds | Exact class of maps $F$ |
|---|---|
| Alternative positive single items | Preserve unions including the empty union |
| Arbitrary nonempty positive conjunctions | Increasing under inclusion with $F(\varnothing)=\varnothing$ |
| Both signs with priority and possibly unconditional grounds | All maps |

For the first row take the [direct image](constructions.md#the-calculation) of $B$ under the relation “item supports claim”. Conversely read off this relation from singleton records. For the second, take the minimal records supporting each claim as its sufficient conjunctions. The rule requiring both of two items separates the first two rows.

For the third, create a ground for each claim $c$ and each $A\subseteq I$. Require every item in $A$. Give it sign $+$ iff $c\in F(A)$ and sign $-$ otherwise. Rank strictly larger premise sets above smaller ones under inclusion. At $B$ the unique maximal active ground for $c$ is its ground for $B$. Thus the [resolution policy](support.md#from-support-to-warrant) realizes the table. “Award on $i$ unless $j$” separates this class from the second. Without unconditional grounds the same construction realizes exactly the maps sending the empty record to the empty set.

This freedom has an identification cost. Fix a known universe of $n$ unit claims in one release profile. For **distinct** records with counts $a,b$, in the unrestricted row any integer between $\max(0,a-b)$ and $\min(a,n-b)$ can be lost from the first to the second. For a proposed loss $t$, take $a-t$ common labels, $t$ exclusive to the first, and $b-a+t$ exclusive to the second. These quantities are nonnegative and fit in $n$ precisely on that interval. Fill the other records independently. In the increasing row the [path bound](../theory/recovery.md#bounds-on-changes-in-claim-identity) can be tighter, even for incomparable records.

## Bounds on the size of joint tests

Keep the [alternative single-item grounds](../theory/recovery.md#identification-by-withdrawal-of-evidence) model. Each claim needs one of a nonempty set $G$ of supporting items. Any act in its release profile $L$ removes it. As before, $n(B,W)$ counts the units needed after admitting $B$ and exercising $W$. Let $m=n(I,\varnothing)$ be total demand.

For an integer $t\ge 0$, suppose we observe

- the full-record baselines $n(I,W)$ for $|W|\le t$,
- all $n(B,W)$ with $|B|+|W|\le t$.

**Sharp bound.** If $m<2^t$, these observations determine the demand of every pair $(G,L)$. Thus with at most seven units, three items and releases in total suffice in each test besides the baselines. The bound concerns how much each test combines. There can be many tests.

Give each unit of demand a copy of the set $S=(I\setminus G)\sqcup(\Lambda\setminus L)$ of items that do not support it and acts that do not release it. Then

```math
n(I,W)-n(B,W)=\#\lbrace S\mid B\sqcup W\subseteq S\rbrace
```

with multiplicities. We therefore know how many copies contain each set of at most $t$ coordinates. Two explanations agreeing on these counts, after cancellation of common copies, form a **$[t]$-trade**. We use the minimum volume result discussed by [Ghorbani, Kamali, Khosrovshahi and Krotov, *On the volumes and affine types of trades*](https://arxiv.org/pdf/1810.02296#page=1).

Here is a direct proof. A nonempty difference at $t=0$ needs at least one copy on each side because totals agree. For $t>0$, choose a coordinate distinguishing two remaining sets. Split each side into sets containing that coordinate and sets omitting it, then erase the coordinate. Each part separately agrees across the two sides through size $t-1$. For the first part include the coordinate in each query, and for the other subtract those counts from the unrestricted ones. Both parts are nonempty, since their sizes agree across sides. Neither part acquires a common copy. Each side thus has at least $2^{t-1}+2^{t-1}$ remaining units by induction.

For sharpness, suppose there are at least $t+2$ coordinates including at least one item. Reserve one item that supports every claim and vary $t+1$ other coordinates. On one side use the even subsets of these coordinates as the sets $S$, and on the other the odd subsets. All other coordinates are absent from $S$. Each side has $2^t$ units and each test through size $t$ misses a coordinate whose toggle pairs the two sides. This gives identical baselines and test results, yet different pairs $(G,L)$. The varying coordinates can mix evidence and release acts. Extra units common to both sides preserve ambiguity.

If $I$ is nonempty and $|I|+|\Lambda|\le t+1$, the observations suffice at every volume. They supply all proper-subset counts and the full set occurs zero times because $G$ is nonempty. Subtract counts of strict supersets in decreasing order of size. The argument requires integer demand and individually sufficient items. For joint grounds a claim requiring all of a large file could be absent on every small record.

The [minimum collection theorem](observations.md) instead fixes the total and counts the tests themselves. It shows exactly which full-record baselines can be omitted from a shortest list.

## Extension to untested records

Use the increasing model with only nonempty positive grounds. Let $\mathcal B$ be the tested records, including $\varnothing$ and $I$, with one count table $f$ for one release profile. Assume it has an explanation. For any $B\subseteq I$ put

$$
l(B)=\max_{P\in\mathcal B:\ P\subseteq B}f(P),
\qquad
u(B)=\min_{Q\in\mathcal B:\ B\subseteq Q}f(Q).
$$

**The assignment on all records is unique up to one renaming iff** the [observed quotient is a chain](../theory/recovery.md#uniqueness-up-to-a-renaming-of-claims) and $l(B)=u(B)$ at every untested record.

Every observed assignment extends by taking, at $B$, the union of assigned sets on tested subsets. This is increasing and preserves each tested value. Thus ambiguity on the observed family persists. If a bound differs, both $l$ and $u$ are increasing extensions of the count table. Their threshold explanations differ even in count at that record. Conversely the chain fixes the observed assignment up to renaming. Choose tested witnesses $P\subseteq B\subseteq Q$ attaining equal bounds. Their assigned sets coincide by inclusion and equal cardinality, forcing the assignment at $B$.

For example, on the tested chain $\varnothing,\lbrace i\rbrace,\lbrace i,j\rbrace$ with counts $0,1,1$, the single claim could require $i$ or accept either item. The untested record $\lbrace j\rbrace$ distinguishes them.

## Simultaneous attainment of bounds

[Molinari, §2.1, Theorem OR-2.1 and the discussion of (2.4)](https://arxiv.org/pdf/2004.11751#page=15), following Manski, illustrates the distinction between bounds on individual coordinates and an attainable family of whole functions. Here an explanation supplies a whole table of losses. The product of the [individual intervals](../theory/recovery.md#bounds-on-changes-in-claim-identity) is an outer bound for that table. To find the exact set, we must keep track of which claims witness several entries at once.

Fix a target record $Y$. For all tested $P$, let $g(P)$ count claims present at $P$ but absent at $Y$. Write $n=f(I)$. A proposed integer vector is attainable exactly when

- $g$ and $f-g$ are nonnegative and increasing,
- $g(Y)=0$ and $g(I)=n-f(Y)$.

Necessity follows by partitioning claims according to presence at $Y$. For sufficiency take disjoint threshold explanations for the two tables. All the claims in the second part are present at $Y$ because $(f-g)(Y)=(f-g)(I)$.

Thus $g(P)=d(P,Y)$ realizes all upper bounds for a **common target** at once. The inequalities follow from the path proof, and $d(I,Y)=n-f(Y)$ by the direct downward step and the lower bound. Taking the ordinary threshold explanation for $f$ realizes every lower bound at once.

For **different targets**, all upper bounds need not be compatible. Take the empty record of count zero, three incomparable singleton records of count one and the full record of count two as the tested family. Any two singletons can have different claims. All three cannot have pairwise different claims.

For a symmetric measure, the largest possible size of $A(B)\mathbin{\triangle}A(B')$ is $2d(B,B')-f(B)+f(B')$. This is also the least path length when each comparable step is charged the absolute change in count. On every path the drops minus the rises telescope to $f(B)-f(B')$.

### Partial losses into one target

Suppose an investigator knows only intervals $l(P)\le g(P)\le u(P)$ for the losses into $Y$. Use nonnegative integers, with $[0,f(P)]$ for an unmeasured loss. Even individually sharp intervals can conflict. If $P\subseteq Q$, a claim lost from $P$ must also be lost from $Q$. For instance, let $P,Q,Y$ have counts $1,2,2$, with $Y$ incomparable with both and three claims in all. Loss one from $P$ and loss zero from $Q$ are separately possible and jointly impossible.

**Interval test.** One explanation meets all the intervals iff for every $P,Q$,

$$
f(P)-f(Y)\le u(P),\qquad
l(P)\le d(P,Y),\qquad
l(P)\le d(P,Q)+u(Q).
$$

Every failure is witnessed by at most two supplied intervals, with the order and counts fixed. Necessity follows from the individual bounds and the fact that a claim lost from $P$ to $Y$ is lost either from $P$ to $Q$ or from $Q$ to $Y$.

**The greatest feasible losses.** Propagate the caps along shortest paths. Put

$$
G(P)=\min\left(d(P,Y),\ \min_Q\lbrace d(P,Q)+u(Q)\rbrace\right).
$$

The preceding argument bounds every feasible loss by $G(P)$. The tests give $l(P)\le G(P)$ and taking $Q=P$ gives $G(P)\le u(P)$. Each term in the minimum is at least $f(P)-f(Y)$ by the counting bound on distance and the first test. Also $G(Y)=0$ and $G(P)\le f(P)$.

The triangle inequality gives $G(P)\le d(P,Q)+G(Q)$. Apply this in both directions to $P\subseteq Q$. The upward step is free and the reverse step costs $f(Q)-f(P)$, so **both** $G$ and $f-G$ are increasing. Number the two groups separately by initial segments. At $Y$ the first group is empty and the second holds $f(Y)$ names, enough to contain the second group at every record. The loss from each $P$ is exactly $G(P)$.

[Lean checks the split](../Normative/Recovery.lean) in `Recovery.realize_split` and the [simultaneous maximum and interval test](../Normative/LossEnvelope.lean) in `realize_lossEnvelope` and `loss_intervals_iff`. The latter proofs need a preorder with a least element and increasing counts. They allow infinitely many records.

**Consequence for [rounding](ordered.md).** On any finite order, if every requested comparison touches one common record, fractional feasibility suffices for integral data. Reverse losses where necessary by the identity below, then set both endpoints to the requested value. All three inequalities hold for fractional weights since the counting and path arguments add nonnegative masses. The construction uses only integers. This argument also works for integral intervals. It places no restriction on the graph of immediate inclusions.

## A joint test for any collection of losses

Continue with one release profile, finite tested records $\mathcal B$ including $\varnothing,I$, increasing counts $f$ with $f(\varnothing)=0$, and $n=f(I)$ unit claims. Write $\ell(P,Y)=|A(P)\setminus A(Y)|$. We are given proposed values for some entries of $\ell$. A small set of records meeting all the comparisons can reduce the size of the test considerably.

Choose $H\subseteq\mathcal B$ containing at least one endpoint of each proposed comparison. Such a set is called a *vertex cover* of the graph of comparisons. Orient each comparison toward an endpoint in $H$, reversing its value if necessary by

$$
\ell(Y,P)=\ell(P,Y)-f(P)+f(Y).
$$

This follows by subtracting the same intersection from each count. Keep all constraints, including any repeated or conflicting ones.

**Criterion.** Use one nonnegative integer table $h_D$ on the records for every upper set $D\subseteq H$ in the inclusion order, including the empty set. A single explanation exists exactly when these tables can be chosen to satisfy the following conditions.

1. Every $h_D$ is increasing and $\sum_D h_D(P)=f(P)$ at every tested record.
2. At each $Y\in H$, the value $h_D(Y)$ is $h_D(I)$ if $Y\in D$, and zero otherwise.
3. For each proposed loss now directed from $P$ to $Y\in H$, its value is $\sum_{D:\,Y\notin D}h_D(P)$.

**Proof.** Group the claims by the set $D$ of records in $H$ at which they are present. Each such set is upper by persistence. Let $h_D(P)$ count the claims of this group present at $P$. This gives the three conditions. Conversely create $h_D(I)$ distinct claims for each group, numbered separately. At $P$ take the first $h_D(P)$ claims of each group. The first condition gives the right counts and inclusion. The second ensures that each claim has exactly the prescribed pattern on $H$. The third then counts precisely the claims lost. This construction works simultaneously for every requested comparison. $\square$

There are at most $2^{|H|}$ tables, each with $|\mathcal B|$ entries. The number depends on the comparisons and records, even when the number of underlying claims is very large. This is an integer feasibility criterion. For a large antichain of endpoints the number of tables can be exponential. Taking $H$ to be one record recovers the preceding test, including the case of a common **source** by reversal.

**An example with arbitrary pairs.** Suppose the tested records besides $\varnothing$ and $I$ are incomparable and have count one, with $n$ claims at $I$. Draw an edge for each requested loss of one. A simultaneous explanation exists exactly when the graph can be colored with $n$ colors. The color of a record is its sole claim. Two such records lose one on comparison precisely when their colors differ. A required loss of zero identifies the two colors, so one may merge those vertices first and reject any resulting loop. Even when each individual test just asks whether two claims differ, the whole collection can impose a global constraint.

### Nested targets

Suppose $H$ is a chain $Y_1\subsetneq\cdots\subsetneq Y_k$ and every loss into it is specified. Put $g_i(P)=\ell(P,Y_i)$ and set $g_0=f$, $g_{k+1}=0$. There is then a direct test with no auxiliary unknowns. Check that

- every difference $g_{i-1}-g_i$ for $1\le i\le k+1$ is nonnegative, integer valued and increasing,
- $g_i(Y_i)=0$ and $g_i(I)=n-f(Y_i)$ for $1\le i\le k$.

Indeed the differences count the groups appearing for the first time at $Y_i$, with the last group never appearing along the chain. At $Y_i$ the later groups sum to zero. The earlier groups including group $i$ sum to $f(Y_i)$, their combined size at $I$, so each is present in full. This verifies condition 2, and the other conditions follow by telescoping.

### Indivisible claims

The integer restriction matters. Take four incomparable singleton records, the empty record and the full record. Let the full count be four and each singleton count two. Ask for loss one between every pair of distinct singletons. Any three can use the sets $\lbrace 1,2\rbrace,\lbrace 1,3\rbrace,\lbrace 1,4\rbrace$. Four are impossible. The six two-element subsets come in three complementary pairs. Four distinct subsets must contain a complementary pair, which loses two.

Yet a fractional solution exists. Give each of the sixteen patterns on the four singletons weight $1/4$, present throughout its pattern and at the full record. Each singleton has eight such patterns and each directed loss has four. Even an exact linear calculation with fractional weights can therefore admit observations impossible for unit claims.

### The exact graph criterion for incomparable records

Suppose all tested records other than $\varnothing,I$ are pairwise incomparable. Form a simple graph on those records, putting an edge between two vertices whenever their loss is specified in either direction. Comparisons involving an endpoint, self-comparisons and repeated entries must agree with the counts and the reversal identity. After these checks they add no constraints.

**Sullivant's criterion in claim notation.** For a fixed graph, fractional feasibility implies whole-claim feasibility for **every** set of integral observations exactly when the graph has no $K_4$ minor. A minor is obtained by deleting vertices or edges and contracting edges. Here $K_4$ is the complete graph on four vertices. A graph containing that minor admits some failure of integrality. Individual datasets on it can still have whole-claim explanations.

To apply [Seth Sullivant, *Normal binary graph models*, Theorem 1.2](https://arxiv.org/pdf/0906.1784#page=2), give each claim one bit per vertex indicating its presence. The total number of rows is $n$ and the number of ones in column $P$ is $f(P)$. On edge $PY$, abbreviate $\ell=\ell(P,Y)$. The entire two-column count table is determined.

| | $Y=1$ | $Y=0$ |
|---|---|---|
| $P=1$ | $f(P)-\ell$ | $\ell$ |
| $P=0$ | $f(Y)-f(P)+\ell$ | $n-f(Y)-\ell$ |

Conversely, the entry for $(1,0)$ recovers the loss. Every binary row is allowed because these records are incomparable. Fractional explanations give nonnegative row weights realizing the prescribed one- and two-column totals. Integer explanations give whole rows with repetitions. These are exactly the two feasibility problems in Sullivant's theorem. The joint tables above give the same fractional test as row weights. Clear denominators, apply the integer construction to the scaled counts, then divide the resulting pattern multiplicities by the scale factor. The four-singleton example is the $K_4$ obstruction.

### Bounds for ordered records

Keep the same vertices. Discard comparisons between comparable records after checking the values forced by inclusion. Write $G$ for the remaining comparison graph. An immediate inclusion $P\subsetneq Y$ means there is no tested record strictly between the two.

**Sufficient condition.** Add every immediate inclusion as an edge to $G$. If the enlarged graph has no $K_4$ minor, fractional feasibility suffices. Set $\ell(P,Y)=0$ on each added edge. The table then forbids the row pattern $(1,0)$ on that edge, even for nonnegative fractional weights. Apply Sullivant's theorem to the enlarged graph. Every row of the resulting integer table respects all immediate inclusions and hence the entire order.

**Necessary condition.** On every antichain of records, the graph of comparisons within that antichain must have no $K_4$ minor. Otherwise take a fractional counterexample on the antichain. Put all $n$ claims on every outside record strictly above some member of the antichain and no claims on the remaining outside records. These choices respect inclusion. Every added comparison has an integral value because one endpoint is constant across the claims. An integer solution would restrict to the impossible one on the antichain.

The sufficient test can reject a harmless order. Take three lower records, three upper records, every lower one included in every upper one, and no requested losses. The immediate inclusions form $K_{3,3}$. Contract two disjoint edges to obtain a $K_4$ minor. Yet any increasing integral counts work by taking the first $f(P)$ claims at $P$. The remaining classification question concerns which **specified zero entries on inclusion edges** remove the obstructions.

The antichain test alone can also miss an obstruction. Make four disjoint chains $L_i\subsetneq U_i$, with no inclusions between chains. Ask for $\ell(L_i,U_j)=1$ whenever $i<j$. The comparison graph is bipartite, and any antichain has at most four vertices. Such a graph cannot contain a $K_4$ minor, since a contraction would leave fewer than four vertices.

Give each of the eight records count two and the full record count four. Each inclusion now forces $A(L_i)=A(U_i)$. After identification the six comparisons give exactly the four-singleton obstruction. Copying each fractional row to both members of each chain works. Whole claims are impossible.

**A stronger necessary test.** One can contract blocks before testing antichains. Partition the interior records into blocks, each connected by inclusion or comparison edges within the block. Require that the order inherited between blocks, after transitive closure, is acyclic. Keep the requested comparisons between blocks. If the contracted problem has a fractional counterexample, so does the original.

To see this, copy each block's count to all its members, request zero on internal comparisons and copy the losses on external comparisons. A fractional solution copies row by row. In any integer solution equal counts along an inclusion force equal sets. The same holds on an internal comparison because its loss is zero. Connectivity forces a single set on the whole block. Such a solution would descend to the contracted problem. In particular, the antichain test is necessary after **every** such contraction.

For the general ordered case, a [finite criterion and a decomposition along shared records](ordered.md) reduce the question for all totals to a bounded test. The decomposition uses the pattern counts recoverable on the overlap.

## Mathematical antecedents

The identification problem combines several known constructions. The following comparisons concern the mathematics, with no claim of priority.

- For $n>0$, the normalized count $f/n$ lies in an order polytope. Binary monotone triggers are indicators of up-sets. See [Stanley, *Two Poset Polytopes*, Theorem 1.2 and Corollary 1.3](https://math.mit.edu/~rstan/pubs/pubfiles/66.pdf#page=3). The least face containing the count identifies comparable points tied in value. The [marked version in Pegel, Propositions 3.2 and 3.12](https://arxiv.org/pdf/1610.01393#page=5) describes the resulting quotient with fixed endpoints.
- The threshold explanation gives a nested family of triggers. After reversing the order, [Mori, Lemma 2.1 and Theorem 2.5](https://arxiv.org/pdf/2307.08447#page=2) relate connected differences of nested ideals to simplex faces. Here consecutive distinct thresholds differ on one interior count level. Other differences are unions of successive levels. All such differences are connected precisely when each interior level is connected and neighboring interior levels are linked, the chain condition after contraction. The direct proof in the [current account](../theory/recovery.md#uniqueness-up-to-a-renaming-of-claims) also supplies a competing **integer** explanation when uniqueness fails.
- For comparable $P\subseteq Q$, writing $g$ and $f-g$ as increasing functions gives the difference constraints $g(P)-g(Q)\le 0$ and $g(Q)-g(P)\le f(Q)-f(P)$. [Joswig and Loho, *Weighted digraphs and tropical cones*, Lemma 2](https://arxiv.org/pdf/1503.04707#page=5) prove tightness of the shortest path bounds for such constraints. Splitting the resulting integer tables into claims shows which bounds and intermediate values are realizable here.

The [ordered case](#bounds-for-ordered-records) also has a positive answer for complete columns on a chain by the [difference test](#nested-targets), independently of the graph bound.
