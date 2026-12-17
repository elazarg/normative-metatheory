# Requirements on families of histories

The treasurer makes two promises about the taxi fare.

1. In every case the club pays after a finite number of days.
2. There is a finite number of days within which the club pays in every case.

A payment on day fifty satisfies the first promise in that case. It also fits the second promise considered in isolation. If payment on day $n$ is possible for every $n$, the second promise fails even though each individual case ends with payment.

## The unit of assessment

Let $H$ be the space of complete histories and $T\subseteq H$ the histories an institution admits. In [Clarkson and Schneider's terminology](https://doi.org/10.3233/JCS-2009-0393), a *hyperproperty* is a set $\mathcal D\subseteq\mathcal P(H)$. The institution satisfies it when $T\in\mathcal D$. As usual we include the empty family in the domain. A separate requirement can exclude it.

A requirement $P\subseteq H$ on individual histories gives the hyperproperty

$$
[P]=\lbrace T\mid T\subseteq P\rbrace .
$$

This operation is called *lifting*. A simple test distinguishes requirements of this form.

**Singleton test.** $\mathcal D$ is a lift if and only if, for every $T$,

$$
T\in\mathcal D\quad\Longleftrightarrow\quad
\forall h\in T,\ \lbrace h\rbrace\in\mathcal D.
$$

Necessity follows by inclusion. Conversely take $P=\lbrace h\mid\lbrace h\rbrace\in\mathcal D\rbrace$. The test includes the case $T=\varnothing$.

The first promise is $[P_\infty]$ in the [payment example](../theory/time.md#visible-and-hidden-deadlines). The second is $\bigcup_d[P_d]$. It fails the singleton test. Moving the choice of deadline outside the individual history changes the kind of rule. Fixing a thirty-day deadline in the order itself gives $[P_{30}]$, an ordinary lifted requirement.

## Evidence from several executions

Write $R(T)$ for the finite prefixes seen in $T$. The observer can obtain any **finite sample** $F\subseteq R(T)$. Each member comes from some possible execution. The observer learns neither the frequency of an execution nor that the sample exhausts every possibility.

- **Hypersafety** means each violating family admits a finite sample that no satisfying family admits.
- **$k$-safety** puts a bound of $k$ on the number of prefixes in such a sample. The prefixes can have different lengths.
- **Hyperliveness** means every possible finite sample is compatible with some satisfying family.

The [record argument](../theory/time.md#the-information-preserved-by-a-record) applies unchanged. Replace a history by a family and a prefix by a finite sample. It gives the decomposition into hypersafety and hyperliveness. For a lifted requirement these two tests agree exactly with safety and liveness of the underlying requirement. A bad prefix suffices as a one-element sample. Conversely if every prefix of a violating history could occur in $P$, the family $P$ itself could explain every sample from that history. For liveness the same family can explain every sample whenever it can explain every individual prefix.

**A uniform deadline is hyperliveness.** Given finitely many payment prefixes, choose a deadline one step beyond the longest. Extend each prefix by paying at the next step if necessary. This gives a family meeting the deadline and explaining the sample. No finite sample can establish that delays are unbounded. The previous section shows that the requirement can nevertheless fail.

Yet the **whole collection** of possible finite prefixes determines whether a common deadline exists. Fix $d$. The deadline works exactly when that collection omits the prefix consisting of $d$ zeros. Now quantify over $d$. Thus two families with the same finite prefixes agree on the existence of a bound, even though no finite sample witnesses its absence. The [Lean proof](../Normative/Hyperproperty.lean) uses preservation of each fixed deadline. The [characterization of safety by preservation](../theory/time.md#the-information-preserved-by-a-record) concerned requirements imposed separately on every execution. Extending its converse to arbitrary hyperproperties would be incorrect.

This leaves two distinct limits on an audit. A long record may be needed to detect a late payment. Many records may be needed to detect a defect in the rule used across cases.

## One decision rule across cases

Take a family $T$ of possible cases. The actor sees $v(h)$ and can choose among $m\ge1$ responses. The acts that meet the task in $h$ are $L(h)$. Ask whether

$$
\exists\pi\ \forall h\in T,\qquad \pi(v(h))\in L(h).
$$

Here $\pi$ is an unrestricted function on the labels that occur. In the [two-gate example](../theory/responsibility.md#the-decision-at-noon), each gate alone admits a successful dispatch. Together the two cases refute a policy based on a blank report. The singleton test fails.

**Bound on evidence.** Suppose that whenever $x\notin L(h)$, an auditor can obtain a finite record of $h$ establishing both the actor's label and the failure of $x$. Then existence of a uniform policy is $m$-safety.

*Proof.* A policy fails to exist exactly when some label admits no common response. For each $x$ choose a case at that label where $x$ fails and retain its certificate. Any other family admitting all those records also rules out every response at that same label. At most $m$ records suffice. $\square$

The bound is sharp. Use one actor label and $m$ cases. In case $j$ every act except $j$ works. The complete set of cases rules out every act. Any sample with fewer than $m$ records can be explained by a proper subset of cases, by retaining one source case per record. An omitted case supplies a successful act. The same construction with infinitely many acts gives a failure that no finite sample can certify.

The [chapter 4 decision tables](../theory/realization.md#information-required-for-a-decision) satisfy the hypothesis when the auditor receives the row and the actor's label. For a requirement of eventual payment, an infinite sequence of delays need not provide even one finite certificate of failure. Finiteness of the menu alone is insufficient.

If the actor instead sets one **ranking** per label and uses it on every menu, a different bound applies. [Two records suffice](alignment.md#two-records-against-a-common-objective) to refute the existence of such a ranking when each can establish a common label and opposite permission judgments about a pair of acts.

The [common witness theorem](../theory/connections.md#complete-registers-and-finite-evidence) gives the general test for a deadline, a response or a ranking shared across cases. A sample refutes the requirement exactly when it excludes every candidate witness. With a complete register one can also use the absence of records.

## Pooling the records of several explanations

An auditor has three possible files, $ab,bc,ac$, with one distinguishable record per case. Each file permits its own choice of priorities. Does one choice work across all three? Yes under the two-record certificate assumption above. Any failure in the pooled file $abc$ would already have shown up in one of the three pairs. For a fixed menu of three acts the answer can change. Let each case rule out just its corresponding act at a single shared label. Every pair permits a common response, yet the triple rules them all out.

Let $\mathcal D$ be the candidate families of histories, $R(T)$ the records available from $T$, and $P_w$ the histories on which witness $w$ succeeds. A family passes when some $w$ covers it, meaning $T\subseteq P_w$. Say that the candidates **cover samples of size at most $k$** if every such sample from $R(\bigcup\mathcal D)$ occurs together in $R(T)$ for at least one $T\in\mathcal D$. The sources of individual records in that candidate may differ from their sources in the pool.

**Bounded witness theorem.** Sample coverage is necessary and sufficient for the following inference to hold for **every** witness task with $k$-safety. If each candidate passes with its own witness, one witness works across all candidates.

If the pool fails, a refuting sample occurs in some candidate by coverage. This contradicts success there. Conversely suppose a small sample $F$ from the pool is missing from every candidate. Offer one witness per $i\in F$. Let it succeed on histories that cannot supply $i$. Each candidate can choose a missing record, while the pool cannot. Failure has the certificate $F$ itself. This also handles $F=\varnothing$ if empty witness types are allowed.

The [unrestricted theorem](../theory/connections.md#when-can-we-use-one-witness-for-all-explanations) requires a greatest candidate. The three pairs have no greatest member. For bounded tasks the assumption can be checked on records alone. It guarantees the inference for the entire class of tasks. A particular task may need less.

**A different test for complete registers.** Let $H(T)$ contain every history whose records all occur in $R(T)$. Equal complete registers always give the same success verdict for a fixed task iff

$$
\forall w\ \exists v,\qquad H(P_w)\subseteq P_v .
$$

Indeed $P_w$ passes and has the same register as $H(P_w)$, which must therefore pass. Conversely if $T\subseteq P_w$ and $R(U)=R(T)$, then $U\subseteq H(P_w)\subseteq P_v$. The replacement witness may change. For instance, if two histories have identical records and one witness covers both, a second witness covering only one can fail individual safety without affecting the verdict.

[Lean proofs](../Normative/CommonWitness.lean) of `Hyperproperty.bounded_uniformization_iff` and `common_preserved_iff`.

## Scope in the metatheory

| Requirement | Evidence and assumptions |
|---|---|
| Every returned ruling is warranted | A lifted safety property when a finite record establishes the ruling and the warrant test |
| Equal admitted records receive equal dispositions | Two completed case records can refute it when both fields are observable |
| Every permissible ruling is attainable | A coverage requirement on the family. With a fixed set of permissible rulings and a possible history for each, any finite sample can be extended by adding witnesses |
| The original and revised procedures have the same possible outcomes | A comparison of two families. It becomes a hyperproperty of a single family if each history is tagged by procedure |

The first and third rows are separate clauses of [institutional performance](implementation.md#failures-of-institutional-performance). Coverage is compatible with the presence of impermissible results. Requiring both correctness and coverage specifies exactly the set of results, provided failure to return is handled separately.

A theory in this project can constrain hidden standards, offices or causal responses. It admits a description by a hyperproperty of the chosen histories exactly when two systems with the same history set always agree on it. This is the [dependence test](constructions.md#1-dependence-on-a-view). For example, a set of public outcomes can omit who had power to choose among them. The [branching example](interfaces.md#smallest-state-preserving-future-possibilities) shows why an additional description of available moves can matter.

[Lean proofs](../Normative/Hyperproperty.lean) · [Obligations over time](../theory/time.md) · [Research index](README.md)
