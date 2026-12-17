# Alignment under incomplete information

The [case study](../theory/alignment.md) fixes a source and a target and compares their permissions. We now vary who knows what. A dispatcher may know too little to choose well. An auditor may know too little to tell whether the dispatch rule works. These are different information problems.

## Choosing after the menu is known

A [channel](communication.md#channels-and-guarantees) can give several reports in the same situation. Let $S_i$ contain the situations in which report $i$ is possible. The sets $S_i$ can overlap. Suppose $P_s$ lists the acts permitted in $s$ independently of the menu. The dispatcher receives $i$, then sees a menu $M$. Only situations in which the menu offers a permitted act impose a requirement. The safe responses are

$$
B_i(M)=\lbrace x\in M\mid
  \forall s\in S_i,\ M\cap P_s\ne\varnothing\Rightarrow x\in P_s\rbrace .
$$

A dispatch office might give staff a separate instruction for every possible menu. Or it might publish one order of priority for each report and let staff choose any maximal act available. The first arrangement looks more flexible.

**Representation.** The following conditions are equivalent.

1. For every report and every finite nonempty menu there is a safe response.
2. For each report the permission sets in $S_i$ form a chain under inclusion.
3. For each report there is one preorder $R_i$ such that $\operatorname{Max}_{R_i}(M)=B_i(M)$ on **every** menu, including infinite ones.

**Proof.** Crossing sets give a two-act menu with no safe response, proving 1 implies 2. Under 2 use the [violation ranking](../theory/alignment.md#one-objective-for-several-situations). The case study shows that every maximal act is safe. Conversely, suppose $x$ is safe. Every situation permitting any rival $y\in M$ permits $x$ as well. So $x$ ranks at least as high as every rival. This proves 3. Every finite nonempty menu has a maximal act, proving 1. $\square$

Thus the office can set priorities in advance without losing a single safe response. See [`Channel.mem_objective_iff` and `Channel.objective_iff_finite_menus`](../Normative/Objectives.lean).

The qualifications matter. Offer all natural numbers and let $P_n$ consist of the numbers at least $n$. The sets are nested. The menu has no safe response and the constructed ranking has no maximal act. Conversely, if only one fixed menu is ever offered, a common response can exist even with crossing sets. The vehicle that visits both gates in the case study is such a response.

### Comparison with full information

A deterministic report $v(s)$ supports these priorities precisely when it does as well as seeing $s$ itself in the following experiments. Take any finite file $F$ of situations and any menu $M$. Each situation in the file requires an act in $M\cap P_s$. Compare the existence of a policy using $v$ with the existence of a policy using the situation itself. Allow a fresh policy for each experiment.

If a situation in the file has no permissible act on the menu, both experiments fail. Otherwise group the situations by report. Within each group the permission sets are nested, so one is smallest. Pick any of its members on the menu. This works for the entire group. Conversely, a crossing pair at one report gives an experiment where only full information succeeds. This is the [incomparable-pairs theorem](../theory/realization.md#information-required-for-a-decision) with full information on one side. [`Channel.objective_iff_full_information`](../Normative/Objectives.lean) derives the equivalence directly from [`Policy.same_tasks_iff`](../Normative/Policy.lean).

### The minimum number of reports

Take finitely many situations. A sender who knows the situation must choose a message before the menu arrives. There is no other information at the receiver. Order the distinct permission sets by inclusion. The minimum number of messages permitting an aligned objective equals the **width** of this order, the largest number of pairwise incomparable sets.

Indeed, each message can cover only a chain. If messages overlap, pick one possible message for each distinct set, using a representative situation. This partitions the sets into at most as many chains as messages. Conversely, report the chain in any chain partition. [Dilworth's theorem](https://people.math.gatech.edu/~trotter/book.pdf#page=129) equates the least number of chains with the width.

For one fixed menu offering a permissible act in every situation, the corresponding minimum is the [size of a smallest set meeting all the permitted parts of that menu](plans.md#feasibility-of-compliance-under-limited-information). For exact recovery of permissions the minimum is the number of distinct sets. These three numbers can differ greatly. On a full menu take the six permission sets

$$
\lbrace a,b\rbrace,\quad \lbrace a,b,c\rbrace,\quad \lbrace a,b,c,d\rbrace,
\qquad
\lbrace a,e\rbrace,\quad \lbrace a,e,f\rbrace,\quad \lbrace a,e,f,g\rbrace.
$$

One message suffices to choose $a$. Two suffice to set priorities for all menus. Six are necessary to recover the exact permission set. The sender could equally well be [an earlier self](capacity.md#messages-to-a-later-self) deciding what to record.

### Two records against a common objective

Consider a family of executions with one report and one permission set per execution. An auditor can certify, in one finite record, the report and the fact that a specified act is permitted while another is forbidden, whenever this is true.

Existence of an aligned objective per report is then **2-safety** in the sense of the [note on hyperproperties](hyperproperties.md#evidence-from-several-executions). A violation supplies two cases with the same report and opposite judgments about a pair of acts. Any family producing both certificates inherits the crossing. This works for arbitrarily many acts. The bound is sharp with two cases and complete individual records, since each singleton admits an objective.

For comparison, disproving a common **response on a fixed menu** can require one record per act. When the fixed menu offers a permitted act in every case, requiring success over all finite menus including that one is stronger. Its failure can be easier to establish. In both arguments the auditor can see something the actor cannot. [`Hyperproperty.objective_safety`](../Normative/Objectives.lean) states the certificate hypothesis.

The [reservation problem](reservations.md) applies these comparisons when the permission sets themselves depend on a hidden assignment of claims. It gives the exact message counts when the sender chooses a reporting rule before learning that assignment.

## Inclusion of policies

Now fix one menu and ask whether **every policy** that meets source requirements $L_s$ also meets target requirements $P_s$. A policy chooses an act for each report, and it must work on every occasion that could give that report. Assume the source admits a policy. The exact test is

$$
\forall i,\qquad
\bigcap_{s\in S_i} L_s \ \subseteq\ \bigcap_{s\in S_i} P_s .
$$

Sufficiency follows by applying the inclusion to the policy's response. For necessity, start with one successful source policy and replace its response at $i$ by any act on the left. If the source admits no policy the implication between policies is vacuous. See [`Channel.policy_inclusion_iff`](../Normative/Alignment.lean).

This gives two different effects of improving information.

- An aligned objective remains possible when reports get finer. Each smaller cell inherits nesting.
- Inclusion of policies can fail after the same improvement. Let $L_1=\lbrace a,b\rbrace$, $L_2=\lbrace a\rbrace$ and $P_1=P_2=\lbrace a\rbrace$. Without information the only successful source response is $a$. With full information a source policy may now choose $b$ in situation 1.

Pointwise guidance refinement implies policy inclusion at every information level. Full information recovers the converse on the fixed menu when a source policy exists. The argument uses free replacement of one response. A [joint plan](plans.md#exact-reduction-to-local-guidance) may link responses across reports.

## Evidence about a ranking

Suppose the auditor knows that the source uses maximal choice for one unknown preorder. We can record required strict comparisons $D$ and forbidden strict comparisons $F$, with edges pointing from better to worse.

- Observing $x$ selected from $M$ forbids $y\succ x$ for every $y\in M$.
- Knowing that $y$ is excluded on the pair of distinct acts $x,y$ requires $x\succ y$.
- Knowing that $y$ is excluded on a larger menu tells us only that **some** rival defeats it. The following tests apply to individual comparisons. A disjunction of possible witnesses carries different information.

Write $D^+$ for reachability by nonempty finite paths. Fix the target preorder $T$ and write $T^>$ for its strict part. Throughout this section both rules use maximal choice on every menu.

| Inference | Exact test |
|---|---|
| The data admit an explanation | $D^+$ has no loop and misses $F$. |
| Some explanation refines the target | Apply the first test to $D\cup T^>$ in place of $D$. |
| Every explanation refines the target, given consistency | $T^>\subseteq D^+$. |

**Proof.** Transitivity forces every edge of $D^+$. A strict comparison cannot form a loop or violate a prohibition. Conversely, if the first test passes, adding equality to $D^+$ gives a preorder with strict part exactly $D^+$. By the [maximal-choice test](../theory/alignment.md#a-ranking-used-as-an-objective), refinement requires every strict target comparison. Adjoining those edges tests possibility. The constructed preorder witnesses failure of necessity for every missing target edge. $\square$

The same closure gives the [least restrictive rule meeting several maximal codes](models.md#one-decision-under-several-possible-codes). With several targets use the union of their strict parts.

An auditor who sees only selected acts has $D=\varnothing$. Even one selection can **refute** alignment. For example, the source selects Saturday with Friday available although the target strictly prefers Friday. Such records alone can never **establish** alignment with a target making any strict distinction. A ranking that ties all acts explains every selection. Learning which alternatives the rule actually excludes would change the evidence. [Skalse and colleagues, Theorem 3.2](https://proceedings.mlr.press/v202/skalse23a/skalse23a.pdf#page=5) make a related distinction in reward learning, with an assumption that every optimal action has positive probability. Our [comparison tests](../Normative/AlignmentEvidence.lean) use no probabilities.

## Two partly observed codes

Consider instead two [schemes](../theory/systems.md#from-force-to-guidance) with fixed meanings for their respective standards. The source and target can use different stocks and grants. Each has a nonempty family of explanations of its own data. Allow **every combination** of source and target explanations. For an explanation $k$, let $B_k$ list all triples $(s,a,x)$ for which the system forbids $x$ when offered alone. In a scheme this settles permission on every menu containing $x$.

For either family $K$ put

$$
B_K^{\rm possible}=\bigcup_{k\in K}B_k,\qquad
B_K^{\rm forced}=\bigcap_{k\in K}B_k.
$$

For source family $K$ and target family $L$ the two tests are

| Guarantee | Exact test |
|---|---|
| Every source explanation refines every target explanation | $B_L^{\rm possible}\subseteq B_K^{\rm forced}$ |
| One source explanation refines every target explanation | $B_L^{\rm possible}\subseteq B_K^{\rm possible}$ |

**Proof.** Refinement between two explanations says $B_l\subseteq B_k$. The first test follows by taking the union over targets and the intersection over sources. The second inclusion is necessary. For sufficiency use the [greatest explanation](../theory/realization.md#existence-and-uniqueness-from-partial-observations) at the source. Its prohibitions realize the whole union simultaneously. The same construction computes possible prohibitions at the target. To test whether a prohibition is forced, deny it and test consistency. $\square$

Two qualifications illustrate the role of the hypotheses.

1. An arbitrary family could contain one explanation barring $x$ and another barring $y$, with neither barring both. For a target barring both, the second inclusion would hold even though neither explanation suffices. Such a family lacks the simultaneous explanation supplied by a scheme.
2. If the two systems read the same ambiguous document, the permissible pairs of explanations may be correlated. Two readings could each give identical guidance on both sides while giving different guidance from one reading to the other. Taking the product would invent mismatches.

These tests concern inclusion alone. If an explanation barring everything is possible, it meets the second guarantee. If we also require [availability on every menu](../theory/alignment.md#a-directional-comparison), each source and target being compared must have identical guidance. A single source can then work against every target only if all target explanations already agree on permission. See [`Scheme.all_aligned_iff` and `Scheme.some_aligned_iff`](../Normative/AlignmentEvidence.lean).

## Outcomes, incentives and authority

In a game one can take the source answer to be the equilibrium profiles and the target answer to be the permitted profiles. Then inclusion says every equilibrium complies. Equilibrium existence and realization of every permitted profile are additional claims. The [two couriers](https://github.com/elazarg/norms-and-gametheory#readme) illustrate how agreement can fail after one gate closes.

A claim of **enforcement** also needs an account of how the mechanism affects conduct. Suppose sanctions change the actor's ranking and the actor always selects a maximal act. On finite menus where compliance is possible, the mechanism guarantees compliance exactly when every permitted act strictly outranks every forbidden act after sanctions, provided every pair can be offered. A sanction that only creates a tie can leave a violation open. To claim the mechanism *made a difference*, compare with [the same background without it](causes.md). Successful enforcement alone cannot establish the motive for compliance.

Another possible target concerns the value of the resulting transitions. [Sierra and colleagues, Definition 5](https://arxiv.org/pdf/2110.09240#page=8) average the changes assessed by an agent across transitions in the paths of a normative world. An average of $+1$ and $-1/2$ is positive. A requirement that no transition worsen the value fails on those same observations. Even the choice of which facts to average presupposes a view of the target. [Gabriel](https://arxiv.org/abs/2001.09768) distinguishes, among others, instructions, intentions, interests and values. None of the inclusion tests chooses between them.
