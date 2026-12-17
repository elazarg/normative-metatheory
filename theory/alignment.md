# Compliance and alignment

The club tells each team to file its roster by Friday. A team uses a service that files on Thursday whenever it can. So far the service has filed every roster on time.

Suppose the service chooses between Friday and Saturday by taking the cheaper day. We would learn nothing about that choice from a hundred Thursdays. We could learn quite a lot from a single week when Thursday was unavailable.

There are two objects of assessment here. We have a record of filings. We also have a rule for choosing a filing date. The first tells us whether the team complied. The second lets us ask whether **following the service's rule guarantees compliance with the club's rule**. We call this a question of alignment.

## An act, a history and a rule

A decision $d=(s,a,M,x)$ records the situation, the actor, the menu and the act taken, with $x\in M$. The act **complies** with system $k$ just when

$$
x\in C_k(s,a,M).
$$

This judgment concerns the requirement we have specified. In the [club's code](systems.md#from-force-to-guidance) compliance requires meeting every binding standard. A different code might permit the least harmful violation in an emergency. An act could then comply with the code while violating one of its standards.

We use **adherence** for sustained compliance. For a history of decisions $d_j$ it means compliance at every applicable $j$. A single breach refutes this claim even if the person complies ever after. One can also ask for a rate over a specified set of occasions. A duty such as [eventual reimbursement](time.md) may require judging an entire history before we can decide whether it was met.

We use **obedience** for compliance motivated by recognition of authority. For example, the team may file on time because it accepts the secretary's authority to set the deadline. It could file on precisely the same dates to obtain an early discount. Even a complete history of decisions could then leave obedience undetermined. The [account of practical authority](../research/authority.md) considers what one might learn by varying reasons and incentives. These are conventions of vocabulary. [Owens](https://davidowensphilosophy.com/wp-content/uploads/2025/06/command-and-obedience.pdf#page=3) uses *conformity* for the neutral relation we call compliance.

## A directional comparison

Call the service's rule the **source** and the club's rule the **target**. Give both systems the same situations, actors and acts. They can have different standards and powers. The source $k$ is **aligned with $l$ in guidance** when

$$
C_k(s,a,M)\subseteq C_l(s,a,M)
\qquad\text{for every }s,a,M.
$$

The inclusion is called *refinement*. Any act the service leaves open must be acceptable to the club. In particular, every way of settling a tie must work. This is equivalent to saying that every decision complying with $k$ complies with $l$. It carries adherence over to $l$ along the same history. The converse from a restricted set of histories can fail, as in the hundred Thursdays.

For example, a service that accepts only Thursday filings refines a rule allowing Thursday or Friday. The reverse fails on Friday. The example also shows why we must specify the **scope** and check **availability**. When Friday is the only option the service permits nothing. The empty set is a subset of every answer. If the service must deliver whenever the club offers a way to comply, add

$$
C_l(s,a,M)\ne\varnothing\ \Longrightarrow\ C_k(s,a,M)\ne\varnothing .
$$

For two **fixed permission sets**, refinement with availability forces equality on all menus. Offer any target-permitted act alone. Availability requires the source to choose it. Since permission is independent of the other offers, it remains permitted wherever it appears. Refinement gives the reverse inclusion. When permission depends on the menu, a service can choose the earliest permissible day and still leave an option whenever the club does.

If we require inclusion even when the club permits nothing, the service must be able to refuse to act. Later we consider a dispatcher obliged to choose and assess the choice only on menus offering a way to comply.

Refinement is transitive. If a scheduling program refines the service's rule and the service's rule refines the club's rule, the program refines the club's rule on the common scope. Mutual refinement gives **equivalent guidance**. A different comparison is **compatibility**. Two rules are compatible at a decision when they permit some common act. If one permits Thursday or Friday and the other Friday or Saturday, the team can comply with both. Neither rule refines the other.

An **implementation** is assessed against a specification. That specification might require any compliant answer, a guaranteed return, or preservation of every option the club intended to leave open. The [three requirements](../research/implementation.md#failures-of-institutional-performance) can be tested separately.

### Other comparisons between systems

A duty, a recommendation and a grant of authority can all change independently. A claim of alignment should say which one matters.

| Intended guarantee | Test on shared objects |
|---|---|
| Every permitted act meets the target's guidance | Source permissions are included in target permissions. |
| Every strict distinction of merit is respected | Each strict target comparison is strict in the source. |
| No extra exercise of power takes effect | Every occurrence recognized by the source is recognized by the target. |
| Every target power remains available on the same occurrences | Reverse the preceding inclusion. |

For instance, two clubs can agree on every filing date yet disagree on whether a secretary can register a late roster. An additional binding standard can shrink permissions. An additional grant can enlarge the set of recognized events. Counting standards gives no general direction for these comparisons.

When systems describe the same situation differently, first specify which situations and acts correspond. To compare powers we also need corresponding occurrences. If the claim concerns later conduct, check the correspondence after each relevant update. [Chapter 4](realization.md#preservation-of-recognition) gives one exact version of this requirement. Agreement on today's filings alone leaves all these comparisons open.

## A ranking used as an objective

Suppose both rules are derived from rankings. Write $R$ for the source ranking and $T$ for the target. Write $x\succ_R y$ when $xRy$ and $yRx$ fails. The choice rule matters even if we know both rankings completely.

| Rule used by both systems | Necessary and sufficient for refinement on every menu |
|---|---|
| Choose any **maximal** act, one with no strictly better rival | $x\succ_T y\Rightarrow x\succ_R y$ for every pair |
| Choose any **greatest** act, one at least as good as every rival | $xRy\Rightarrow xTy$ for every pair |

**Proof.** Under maximal choice a strict target comparison bars the worse act on the pair. The source must bar it too. Conversely, every act the target excludes from a menu has a strictly better rival there. The source retains that rival's advantage and so excludes the act.

Under greatest choice, $x$ is chosen on the pair precisely when $xRy$. Inclusion of the choices therefore requires inclusion of the weak comparisons. If that holds, an act beating or tying every rival in the source also does so in the target. $\square$

For maximal choice, adding strict comparisons can remove choices. For greatest choice, adding weak comparisons can admit choices. In particular, an incomparable pair leaves two maximal choices and no greatest choice. On a finite nonempty menu a maximal act always exists. Repeatedly moving to a strictly better act must stop, since a strict comparison is transitive and cannot lead back to its starting point.

The two tests use all pairs. Agreement on the best act in one large menu gives neither test. More generally, [contraction and expansion](../research/models.md#one-relation-on-acts) explain when testing menus of at most two acts suffices. A source choice survives contraction to each pair containing it. If it survives each such pair in the target, expansion restores it on the original menu. Include the singleton when testing a one-act menu.

### A proxy that never reverses a preference

Consider an objective that gives a point for filing on Thursday and zero otherwise. The club ranks Thursday above Friday above Saturday. Improving the score never makes the club worse off. Yet on Friday morning the service may choose Saturday.

[Skalse and colleagues](https://arxiv.org/pdf/2209.13085#page=5) study whether improving one expected return can lower another. When acts are policies and rankings come from those returns, the absence of such a reversal is exactly

$$
x\succ_R y \ \Longrightarrow\ \neg(y\succ_T x).
$$

This condition is symmetric. The objective of relying on **any** maximal choice is directional. We need one additional condition. Whenever the target strictly prefers one act to another, the proxy must decide the pair strictly in some direction. Absence of reversals then determines which direction. A tie or incomparability can defeat the guarantee just as a reversal can.

## One objective for several situations

Return to the [bus dispatch](responsibility.md#the-decision-at-noon). Suppose this time the dispatcher has a third option. A smaller vehicle can visit both gates in time, if available. The club permits any dispatch that collects the team.

| Team's location | Send bus east | Send bus west | Visit both |
|---|---|---|---|
| East | Permitted | Forbidden | Permitted |
| West | Forbidden | Permitted | Permitted |

With no news of the team's location, the dispatcher can arrange a pickup by visiting both gates. But the vehicle might be reassigned **after** the dispatch office sets its priorities. If only the bus remains, the first row requires east above west and the second requires west above east.

Let $P_s$ be the set of permitted acts in situation $s$. Fix one report, and consider all situations that could give rise to it. We want a single ranking $R$ for that report such that

$$
M\cap P_s\ne\varnothing\ \Longrightarrow\
\operatorname{Max}_R(M)\subseteq P_s
$$

for every such $s$ and every menu $M$. Here $\operatorname{Max}$ means all maximal acts. This is conditional on compliance being possible **in the actual situation**. A choice need not satisfy a permission set disjoint from the menu.

**One ranking works exactly when the permission sets are nested.** For every two situations behind the report, either $P_s\subseteq P_t$ or $P_t\subseteq P_s$.

**Proof.** For a single set $P$, every member must rank strictly above every nonmember. Offer just the two acts to see necessity. Conversely, as soon as the menu offers a member, that act defeats every nonmember.

If two sets cross, take an act from each that lies outside the other. The same ranking would have to order this pair strictly in both directions.

For the converse, write $A_x$ for the situations behind the report in which $x$ is permissible. Rank $x$ at least as high as $y$ when $A_y\subseteq A_x$. Suppose some situation permits $x$ and forbids $y$. Every situation permitting $y$ must then have a larger permission set, by nesting, so it too permits $x$. Thus $A_y$ is a proper subset of $A_x$, as required. $\square$

This construction uses the [ranking by violations](systems.md#from-force-to-guidance) again. Each possible situation supplies one standard. It also leaves the **most discretion** of any ranking that works. Every strict comparison it makes has a witness, a situation permitting one act and forbidding the other. Every successful ranking must make that comparison. The maximal-choice test gives the desired inclusion.

A report can therefore lose information about permissions and retain everything needed to set priorities. If one instruction allows only Thursday and another allows Thursday or Friday, rank Thursday above Friday and both above Saturday. The service can meet either instruction whenever the menu allows it, without knowing which instruction was issued.

There is a stronger conclusion. Suppose the office can give a safe instruction for each finite nonempty menu separately. It can publish a single ranking in advance for each report and preserve **every safe response**. The [research note](../research/alignment.md) proves this and derives the minimum number of reports, the evidence needed to disprove the existence of an objective and the limits of inference from observed choices. The Lean proofs are in [Alignment](../Normative/Alignment.lean), [Objectives](../Normative/Objectives.lean) and [AlignmentEvidence](../Normative/AlignmentEvidence.lean).
