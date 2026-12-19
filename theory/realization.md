# 4. The adequacy of a representation

[Reading guide](README.md) · [Proof guide](../Normative/README.md) · [Previous chapter](recovery.md) · [Case study in responsibility](responsibility.md) · [Open questions](../research/README.md#open-problems)

A register that lists the balance of each account may be adequate for collecting payments. If two creditors have separate powers of release, updating a balance can require knowing how much is owed to each. The adequacy of the register depends on the operations it must support.

[Chapter 3](recovery.md) fixed a family of observations and studied the systems consistent with them. Here we also consider the converse problem. Given a system and a proposed description, we seek conditions under which the description preserves the judgments, effects of actions and choices available in the system.

<a name="choose-what-corresponds"></a>

## Correspondence between two descriptions

A description $P$ supplies admissible points $h\in H$ and observations $b(h)$. A point might be a dated entry in a complete history. The target $\mathcal N$ has situations $s\in S$ and observations $o(s)$. These could include the [four maps](systems.md#a-frame-and-four-observations) evaluated at stated arguments, or just the amount due. Specify the comparisons before testing them.

An interpretation $\iota$ fixes which points correspond to which situations and how to read the observations in a common vocabulary. In the functional case write $p:H\to S$ for the correspondence and $d$ for the reading. For the specified current observations write $P\models_\iota\mathcal N$ when

$$
p[H]=S,\qquad d(b(h))=o(p(h))\quad\text{for every }h\in H .
$$

The first requirement is coverage. The second tests the answer at every representative. If the reading is free, a reading on realized observations exists iff $o\circ p$ is constant on each fiber of $b$. Give each observed value the answer of any representative. With a prescribed reading, verify the equation itself. Allowing the reading to consult hidden facts would change the test.

If neither side determines the other, compare pairs in a relation $J\subseteq H\times S$ instead. Require the equation on every pair and specify which projections of $J$ must be onto. Agreement on an overlap leaves the rest untested. A record compatible with two different rulings may still determine a set of possible rulings. Changing the target to that set changes the question.

The same interpretation must work jointly across the chosen observations. For example, a renaming of claims chosen anew after every release would defeat the [test of identity](recovery.md#uniqueness-up-to-a-renaming-of-claims). A single named explanation that applies on several files might [require several distinct grounds](../research/support.md#representation-of-a-reason-by-a-single-ground). When comparing interventions, specify which edits or acts correspond and check their results too.

<a name="does-a-partial-description-admit-a-system"></a>

## Existence and uniqueness from partial observations

The [representation theorem in chapter 1](systems.md#joint-representation-of-rankings-permissions-and-recognition) allows us to choose a scheme after seeing the complete pattern of conduct and recognition. Here the scheme is given in advance. The observations can be partial, and a single assignment of standards to situations must account for all of them.

Fix the frame, candidate standards, their contents $P_n(s,a)$, which are mandatory, and the grants $G(s,e,t)$ that could authorize each possible occurrence. Allow any fixed implications $(s,n)\Rightarrow(t,m)$ between live standards, including across dates. Use the [violation preorder](systems.md#from-force-to-guidance), require compliance with the mandatory part, and recognize an occurrence iff some eligible grant is live at its source. Require inertia. On recognized transitions, only the specified implications restrict which standards can enter or leave the set.

For each test the table gives a witness that must be live at $s$. The data may affirm, deny or omit any test.

| Test at $s$ | Witness $n$ |
|---|---|
| $m$ is live | $n=m$ |
| Actor $a$ is barred from $x$ | $n$ is mandatory and $x\notin P_n(s,a)$ |
| $x$ fails to be at least as good as $y$ for $a$ | $y\in P_n(s,a)$ and $x\notin P_n(s,a)$ |
| The step $s\xrightarrow e t$ counts | The step is possible and $n\in G(s,e,t)$ |

Thus an observed permission denies a prohibition. An observed weak comparison denies a failed comparison. This choice of signs matters.

Form the **least** set of excluded pairs $(s,n)$ satisfying three rules.

1. Exclude every witness of a denied test.
2. If an implication's conclusion is excluded, exclude its premise.
3. On a possible step, if every eligible grant is excluded at the source, carry exclusions of each standard across the step in both directions.

Write $V^*(s)$ for the standards left at $s$. In particular, an empty grant list activates the third rule immediately. Missing evidence of recognition alone does not activate it.

**Representation theorem.** A system exists iff every affirmed test has a witness in $V^*$. When one exists, $V^*$ is the greatest assignment under pointwise inclusion. Each $V^*(s)$ contains every standard that could be in force at $s$ in any solution. The corresponding system realizes every individually possible test in the table simultaneously.

**Proof.** Every solution omits the exclusions. The first two rules follow from the observations and implications. In the third no solution can recognize the step, so inertia equates its endpoint stocks. Conversely take every surviving pair. The first two rules ensure the denials and implications hold. If this stock rejects a step, all its grants are excluded, so the third rule gives precisely the required equality. This constructs a system provided the affirmations have witnesses. A witness in any smaller solution survives in this one. $\square$

**Relation to Horn logic.** For a finite instance let $p_{s,n}$ mean that $n$ is live at $s$. Write $g=\bigvee_{k\in G(s,e,t)}p_{s,k}$. Inertia gives two clauses for each standard,

$$
\neg p_{s,n}\lor p_{t,n}\lor g,\qquad
\neg p_{t,n}\lor p_{s,n}\lor g.
$$

An affirmation is a disjunction of witnesses, a denial gives a negative unit clause for each witness, and an implication has one negative premise literal. Each clause has at most one negative literal. These are **dual Horn** clauses. Taking absence as the Boolean variable turns them into Horn clauses. The three exclusion rules are exactly forward propagation on the clauses with a conclusion. Each affirmation checks that its witnesses have not all been excluded. This is an application of [classical Horn satisfiability](https://doi.org/10.1016/0743-1066(84)90014-1). The modeling choice is which observations and changes have this form. The closed-set proof also covers infinite witness lists, beyond ordinary finite clauses.

**The independent case.** Drop the implications and take a frame without transitions. Each test asks whether a known pool of possible witnesses contains at least one live item. For consistent finite data this is noiseless group testing. Remove every item in a negative pool. The survivors are the largest set consistent with the outcomes, exactly the COMP rule in [Aldridge, Johnson and Scarlett, Lemma 2.1](https://arxiv.org/pdf/1902.06002#page=45). For arbitrary observations one must also check that every positive pool still has a witness. The second and third exclusion rules above account for dependencies between items and for inertia.

**A boundary.** Suppose an occurrence requires two grants jointly and the file denies recognition. Keeping either grant alone throughout is consistent. Any stock containing both solutions violates the denial. The dual Horn property is lost, since the denial now says $\neg p_{s,g_1}\lor\neg p_{s,g_2}$. In contrast, affirming joint authority alone merely requires two positive units. Which questions are recorded matters.

**Identification.** Given consistent data, a test is forced iff adding its denial leaves some affirmation without a witness. The whole system is unique iff this happens for every assertion that $n\in V^*(s)$, challenged separately. Indeed every alternative must omit some surviving pair since force determines the system at fixed rules.

For example, a duty is present before an attempt and absent after it. Deny recognition. This excludes every grant, then carries the exclusion of the duty back to the start, contradicting its presence. Recognition is forced even if nothing was recorded about it. With two interchangeable grants the same observations need not identify which grant was live.

The result permits hidden recognition and histories that merge. A prescribed transmission on recognition, or permission by maximal choice, can break the argument. The [inverse problem for transmission](../research/force.md#when-recognition-is-hidden) explains why.

## Preservation of recognition

Let $p:H\to S$ be a surjection. Require the same standards to be in force at $h$ and $p(h)$, and keep event labels fixed. Suppose the description has possible successors $U_H(h,e)$ and recognized successors $T_H(h,e)\subseteq U_H(h,e)$. To preserve every possible result **together with whether the act counted**, require

$$
p[T_H(h,e)]=T(p(h),e),\qquad
p[U_H(h,e)\setminus T_H(h,e)]=U(p(h),e)\setminus T(p(h),e).
$$

These equations permit every concrete step to project, and every target step to lift with the same recognition status from each representative. Induction gives both statements for finite paths. Conversely one-step paths suffice to test the equations. Suppose the detailed system satisfies inertia and the standards in force at $p(h)$ depend only on those in force at $h$. Lifting a rejected step then proves inertia for the summary.

**Why both equations matter.** A holder files a release after the debt has already been paid. In one outcome it is accepted and in another rejected. Both leave the same empty balance. Collapse the two outcomes to $t$. The images of *all* outcomes and of *accepted* outcomes are both $\lbrace t\rbrace$. Taking these images for $U,T$ would certify that the attempt always counts. The second equation fails because rejection was possible.

**Exact test for a proposed summary.** At each event the two images on the left must be constant on fibers of $p$ and disjoint. Necessity follows from the equations. Conversely take their union as the possible successors and the first as the recognized successors. This gives the unique solution. Constancy tests whether the past still matters. Disjointness tests whether the chosen description of a result can record its status. See [how many distinctions are needed](../research/interfaces.md#separating-recognized-and-rejected-outcomes).

Sometimes the question concerns only what an actor can secure. For a nonempty set $I$ of points the actor cannot distinguish, let $D(h,x)$ be all replies to act $x$ and let $q$ give the observed result of a reply. Retain

```math
W_I(x)=
\begin{cases}
\bot & \text{if some }h\in I\text{ admits no reply to }x,\\
\bigcup_{h\in I}q[D(h,x)] & \text{otherwise}.
\end{cases}
```

In this test an act must have a possible outcome throughout the class. A refusal or timeout can itself be a possible outcome. The act guarantees a goal $Y$ iff $W_I(x)\ne\bot$ and $W_I(x)\subseteq Y$. Include recognition in $q$ if the goal requires it. This summary is exact for **all** such goals. The whole result space tests availability, and for two available acts or descriptions with different sets, taking one of the sets as goal separates them. Two hidden points with respective replies $\lbrace 0\rbrace,\lbrace 1\rbrace$ can be replaced for this test by a single point offering both. Replacing one reply set by the empty set and the other by both results preserves the union but defeats every guarantee.

This calculation uses the applicability and action image of [Cimatti and Roveri, Definitions 2 and 3](https://www.cs.cmu.edu/afs/cs/project/jair/pub/volume13/cimatti00a.pdf#page=5) in conformant planning. First require the action to be available in every possible state. Then collect all resulting states and apply $q$. [Plotkin's powerdomain construction, p. 454](https://homepages.inf.ed.ac.uk/gdp/publications/Powerdomain_Construction.pdf#page=3) retains a nontermination marker alongside possible terminating results. Our guarantee summary forgets the other results whenever an act is unavailable somewhere. To study which results remain possible as well as what is guaranteed, keep the two pieces separately.

<a name="when-one-situation-admits-several-reports"></a>

## Overlapping reports

One of three desks is closed. A slip names an open desk. Any two closures are consistent with the same slip, so the report cannot always identify the closed desk. Yet it always tells a courier where to go.

Formally let $p:H\to S$ be onto, with $S$ finite and nonempty. An actor sees $r(h)$ at a concrete point. The possible situations at each realized report form the family

$$
\mathcal E=\bigl\lbrace p[r^{-1}(z)]\mid z\in r[H]\bigr\rbrace.
$$

These sets cover $S$ and may overlap. The same situation can have different representatives with different reports. Compare two such families. Assume the facts and acceptable acts depend on the situation alone.

**Recovering a fact.** Join two situations if they occur together in some member of $\mathcal E$. A fact $a:S\to Y$ can be recovered from the report everywhere iff it is constant on each connected component. Indeed it must be constant on every member, and then equality propagates along paths. Conversely each report lies within one component. Thus two families allow recovery of exactly the same Boolean facts iff their component partitions agree. The indicator of a component detects a difference.

**Finding an acceptable response.** Fix $m\ge 1$. Two families agree on existence of a policy for every assignment of acceptable acts with at most $m$ available acts iff they agree on which sets of at most $m$ situations can occur together in one report.

A policy chooses one act for each report, acceptable at every situation in its set. If no policy exists, some report has no common act. Each available act then fails somewhere in that set. Choose one witness per act. A report on the other side containing all the witnesses gives the same failure. With no acts both sides fail. Conversely suppose a nonempty set $K$ of at most $m$ situations can occur together only on the first side. Offer one act per $s\in K$ and make that act fail only at $s$. The first side fails, while every report on the second side omits a witness and therefore admits an act.

The slip gives the three pairs of possible closures. Withholding the slip gives a single class containing all three. Both arrangements recover only constant facts about the closure and agree on every task with at most two acts. Choosing an open desk separates them with three. Each slip does establish a fact, namely that the desk it names is open. Which fact the courier can establish depends on the slip.

## Information required for a decision

Now fix one task and vary the menu. Assume each view is a function of the situation itself, so its classes form a partition. Fix finite situations $S$, acts $X$ and sets $L(s)\subseteq X$ of acceptable acts. These can be permissions, acts guaranteeing a goal, or their intersection. In this comparison a common menu $M$ restricts each set to $L(s)\cap M$. A file $F$ is any nonempty subset of $S$ still under consideration. Restricting the file leaves $L$ fixed.

A policy using a view $v$ must select one act per observed value that works on every compatible situation in $F$. By [chapter 2](cases.md#joint-possibilities-and-feasible-decisions) the test is nonempty intersection within each observed class.

**A fixed menu.** Call a nonempty set of rows $K$ a *boundary subtable* for $M$ if $\bigcap_{s\in K}(L(s)\cap M)$ is empty and no proper nonempty subset has this property. This is the decision-table notion of [Azad, Chikalov, Moshkov and Zielosko, §II](https://annals-csis.org/proceedings/2012/pliks/140.pdf), applied after restricting the acts. We include a singleton when a row has lost all its acts. A view supports a policy on $F$ exactly when it separates at least two rows of every boundary subtable contained in $F$. Indeed failure within one class has a minimal witness by finiteness, and a witness left entirely in one class prevents a common choice.

Consequently two views agree for **every file at a fixed menu** exactly when the same boundary subtables lie wholly in one class of each view. For necessity use the subtable itself as the file. Every split into two or more classes then gives a policy by minimality. For sufficiency use the previous test. The same criterion applies menu by menu to any prescribed family of menus. An unrestricted choice of menus simplifies it further.

**Theorem.** Two views $v,u$ give the same verdict on existence of a policy for every file and menu iff

$$
v(s)=v(t)\iff u(s)=u(t)
\quad\text{whenever }L(s),L(t)\text{ are incomparable by inclusion}.
$$

**Necessity.** For an incomparable pair choose one act exclusive to each side. With just those two situations and those two acts, a policy exists precisely when the view separates them.

**Sufficiency.** Suppose the test fails for $v$. Inside a single observed class take an inclusion-minimal nonempty family of situations whose acceptable sets have empty intersection with the menu. A singleton defeats every view. Otherwise its sets are pairwise incomparable. If one contained another, deleting the larger would preserve failure. Thus $u$ also puts the entire family in one class and fails. Interchange the views for the converse.

This theorem compares **views**, even when a single failure needs more than two witnesses. With all three acts available, the sets $\lbrace a,b\rbrace,\lbrace b,c\rbrace,\lbrace a,c\rbrace$ meet pairwise but have no common act. Separate any one situation and a policy exists. Two different separations can both work here yet differ on a smaller menu.

**Recovering all options and choosing one.** For exact recovery of $L$, the coarsest adequate partition groups equal sets. For a single choice, even the coarsest adequate partition can fail to exist. [Simas, Supplement S13.1, especially Proposition S13.3](https://arxiv.org/html/2603.14689v3#as1_A13.SS1), gives the three rows $\lbrace a\rbrace,\lbrace a,b\rbrace,\lbrace b\rbrace$. We may merge the middle row with either neighbor. Merging both pairs forces a single class with no common choice. In fact the two mergers agree on policy existence for **every** file and menu by the theorem. Thus even an entire equivalence class for the comparison above may lack a coarsest representative.

In particular a report distinguishing $\lbrace a\rbrace$ from $\lbrace a,b\rbrace$ alone can be dropped for all these existence tests. It still tells the actor when $b$ is an option. The [inquiry result](../research/inquiry.md#simplification-of-reports) extends the theorem to adaptive requests for total, fixed reports. It also shows why a request that can fail needs a separate account of availability.

For [overlapping reports on a fixed task](../research/reservations.md#replacing-another-imperfect-report), compare all groups in which each row rules out some act accepted by the others. With the three sets $\lbrace a,b\rbrace,\lbrace b,c\rbrace,\lbrace a,c\rbrace$, a report leaving the triple together can be distinguished from a family leaving every pair together but never the triple. For comparison with full information, pairs still suffice.

---

[Reading guide](README.md) · [Proof guide](../Normative/README.md) · [Previous chapter](recovery.md) · [Case study in responsibility](responsibility.md) · [Open questions](../research/README.md#open-problems)
