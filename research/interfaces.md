# Information shared between parts of a model

A rule for deciding a case from the admitted record can take a witness's statement as given. A rule for assessing the reliability of the same statement may require information about the witness's memory. The information one part of a model must supply to another therefore depends on the judgments the second part must make.

## Sufficient information for a family of observations

Let $S$ consist of possible internal histories. For each external question or experiment $q\in Q$ let $a_q(s)$ be its answer. The answer can itself be a set of possible decisions, a joint probability law or the responses to a sequence of requests. Include unavailability as an answer where it matters. A proposed summary $p:S\to Z$ suffices iff

$$
p(s)=p(t)\quad\Longrightarrow\quad
s\sim_Q t,\qquad
s\sim_Q t\iff \forall q\in Q,\ a_q(s)=a_q(t).
$$

**The smallest exact summary is $S/{\sim_Q}$.** Every answer descends to the quotient. For any sufficient $p$, send each realized $p(s)$ to the class of $s$. This is well defined and gives the quotient as a function of $p$. Two summaries recoverable from each other therefore differ only by a bijection on their images. This is the [dependence test](constructions.md#1-dependence-on-a-view) applied to a family of questions.

For two clients, $\sim_{Q_1\cup Q_2}$ is the intersection of their equivalence relations. Giving the pair of minimal summaries, restricted to pairs that actually occur, is already minimal up to renaming. For a new client it is enough to check whether it separates anything currently identified. The smallest summary can be the entire history.

| Subject | Sufficient input under the indicated model | Further information that may be needed |
|---|---|---|
| [Warranted findings](adjudication.md) | Admitted record and standard of proof | The witness's sincerity |
| [A correct response to a message](communication.md) | Possible combinations of messages, recipient information and correct answers | The effect of changing the order of inquiries |
| [Common knowledge](belief.md) | The group's reachability components and the fact's truth set | The first person to learn the fact |
| [Recall](capacity.md) | Reachable answers to the specified cues within the time limit | The effect of asking on subsequent recall |
| [Value of an inquiry](inquiry.md) | Joint law of facts and possible observations under the available actions, costs and payoffs | The duty to investigate |
| [Institutional action](organizations.md#representation-of-an-organization-as-one-actor) | Public state and possible next public states for every move, when the lifting test holds | Individual responsibility within the institution |

## Conditions for independent descriptions

Let $L\subseteq X\times Z\times Y$ describe all possible combinations of private details on two sides of a proposed shared record $z$. Each side sees its projection. Combining the sides by [matching records](kinds.md#theories-as-classes-of-models) recovers $L$ exactly iff

$$
(x,z,y),(x',z,y')\in L\quad\Longrightarrow\quad (x,z,y')\in L .
$$

Necessity follows because the two projections allow that combination. Conversely any pair joined through $z$ has witnesses of the form on the left. Thus **each fixed record must allow every recombination of the private details**. This is the [product criterion](comparison.md) within each record. Otherwise retain the missing dependency, for example a common source, or keep the two sides together.

To preserve just a guarantee or possibility, apply the [decision theorem](composition.md#joint-information-needed-for-a-decision) to the success set and the two projections. This can work even when reconstruction adds new histories.

For probabilities, multiplying conditional distributions reconstructs the joint law exactly under conditional independence given $z$, by definition. The set test alone cannot ensure that. Given a fixed true bit, two reports each have error probability $1/4$. Independent errors give two wrong reports with probability $1/16$. Copying the first report gives $1/4$. Even full support allows dependence, for example a half-and-half mixture of these mechanisms. Separate accuracy rates therefore suffice for some single-witness questions and fail for corroboration.

## Information retained between events

A person or institution may have to answer further questions after events. Take states $S$, present observations $p_0:S\to Z_0$, and relations $U_e$ for each observable event label $e$. Preserve exactly the present observations and the possible next states after each label, from **every** representative. If recognition is observed, split a label into recognized and unrecognized occurrences. If probabilities matter, sets of successors alone do not suffice.

A summary $p$ works iff $p_0$ factors through $p$ and

$$
p(s)=p(t)\quad\Longrightarrow\quad
p[U_e(s)]=p[U_e(t)]\quad\text{for every }e.
$$

The brackets here denote direct image. This is the [organization criterion](organizations.md#representation-of-an-organization-as-one-actor). The point is to find the least information needed to meet it.

### Smallest state preserving future possibilities

Start with the fibers of $p_0$. Take the least family $\mathcal B$ of subsets of $S$ containing those fibers and closed under complements, arbitrary unions and the following operation for each $e$.

```math
\operatorname{Pre}_e(B)=\lbrace s\mid U_e(s)\cap B\ne\varnothing\rbrace
=(U_e^\top)_!B .
```

This uses just the [relation operation](constructions.md#the-calculation) backwards. The least family exists by intersection. Identify $s,t$ if they belong to exactly the same members of $\mathcal B$. Let $`p_*`$ send a state to its class.

**Theorem.** $`p_*`$ works, and is a function of every summary that works. Thus it is unique up to renaming among the coarsest exact summaries.

Each class is the intersection of all members containing any one representative, since complements distinguish the other direction. It belongs to $\mathcal B$ by closure under arbitrary intersections. States in one class therefore agree on $`\operatorname{Pre}_e(B)`$ for every class $B$. This gives equality of their sets of successor classes. Conversely, for any working $p$, the unions of its fibers contain the original observations and are closed under all three operations, the last by equality of successor images. They contain $\mathcal B$, so equal $p$ implies equal $`p_*`$. This is the [coarsest stable partition](https://drops.dagstuhl.de/opus/volltexte/2021/14408/pdf/LIPIcs-CONCUR-2021-31.pdf#page=3), also called the quotient by bisimulation respecting $p_0$.

For total deterministic events, the classes are just equality of observations after every finite word, including the empty word. That equality is itself stable by prefixing an event. Conversely stability implies agreement after every word by induction. This recovers the [memory theorem](capacity.md#minimum-memory-for-a-task). Branching matters. One state can take $e$ to a state offering both $x,y$. A second can take $e$ to either of two states each offering only one. The traces agree if all three continuations terminate after their next move and current observations agree throughout. Only the first guarantees that the later actor will have a choice.

### Minimum state space for a code

Take $p_0$ to be current guidance and any facts supplied publicly. For finite nonempty $S$ the least number of extra labels sufficient alongside $p_0$ is

$$
\max_z\bigl|\lbrace p_*(s)\mid p_0(s)=z\rbrace\bigr|.
$$

Different classes inside a fiber need different labels, since $`p_*`$ must be recoverable. Number them separately within each fiber to attain the bound. The labels can be reused across fibers.

**Dormant grants.** There are $k$ possible grants. Initially any subset may be live. The stage is public, the grants impose no conduct requirements, and all acts are permissible. For each $j$ the event $e_j$ is possible. It introduces a duty excluding $y$ from the menu $\lbrace x,y\rbrace$ if grant $j$ is live and otherwise preserves force. After that one event the process terminates. Only stage and guidance are observed.

Any two initial subsets give different guidance after testing a grant where they differ. Thus the single initial observation requires $2^k$ labels, or exactly $k$ bits. This suffices since terminal histories with the same public observation have no further behavior to distinguish. Recording all grant identities forever would keep unnecessary information. Recording only today's guidance would lose an arbitrarily large amount.

### Prediction of updates and future possibilities

Observe force and label each edge by its [input facts](kinds.md#history-and-memory-in-the-determination-of-force) $b$. Let $D_b(s)=\lbrace V(t)\mid s\xrightarrow b t\rbrace$. For each realized force $F$ and label $b$ compare two tests.

| Question | Necessary and sufficient condition |
|---|---|
| Prediction of force by one function $\Phi(b,F)$ given the event | The union of $D_b(s)$ over $V(s)=F$ has at most one element. |
| Preservation of future possibilities by force alone | All those $D_b(s)$ are equal, including emptiness. |

The first is the transition test on edges. The second is stability above. Together they give a deterministic partial transition on stocks, with its domain specifying availability.

Two states of equal force, only one with a $b$ self-loop and no other edges, pass only the first. Two states of different force, one with $b$ edges to both, pass only the second. If every label is always available, the first implies the second.

For retained context $d$ apply stability to $(d,V)$, checking also that it determines the present observations. If sufficient, this summary is minimal exactly when it is recoverable from $`p_*`$.

## Separating recognized and rejected outcomes

The [recognition test](../theory/realization.md#preservation-of-recognition) keeps labels fixed. Suppose we observe several systems on the same finite frame. A step has a vector of recognition bits, one per system. At a proposed summary state $s$ and label $e$ let $M(s,e,t)$ be the set of vectors possible on steps to summary state $t$. Assume current observations, including force in each system, and these sets for every $e,t$ agree across representatives of $s$. Keep the **joint** vectors. Two systems always agreeing can otherwise look like two always disagreeing.

We can represent these steps in a new frame by making enough copies of each $t$ to record the different recognition patterns. Each copy must give the original current observations and the same next possibilities after erasing copy indices but keeping recognition vectors. The exact number is

$$
m(t)=\max\bigl(\lbrace 1\rbrace\cup\lbrace |M(s,e,t)|\mid s,e\rbrace\bigr).
$$

From any given source copy under one label each target copy can carry only one vector. This proves the lower bound. Conversely inject the vectors for each $(s,e,t)$ separately into the copies of $t$. From every copy of $s$ put in the corresponding steps and use the vector's bits for the recognition subsets. This realizes exactly the required possibilities. Each rejected component preserves its force because some concrete step witnessed that vector. The copy index need not be disclosed to anyone.

**Representing a history versus naming an endpoint.** In this construction the chosen target copy may depend on the arriving step. It gives a representation of paths by choosing a starting copy and following those assignments. A single map on the original endpoints can need more distinctions. Take three terminal points with identical observations. For each of the three pairs give a different source one act leading to the pair, with one result recognized and the other rejected. Use constant force. Two copies of the common terminal state suffice above. Any fixed assignment of the three original endpoints to copies must separate each pair, so it needs three.

## Complete histories and available strategies

Fix a finite horizon and one actor with perfect recall of reports and chosen acts. Suppose the possible responses and reports after a prefix depend only on the actual prefix and next act. Include an explicit failure when an act is unavailable. Retain the joint trace of reports, chosen acts and terminal result, including early failure. Stop at failure, recording the failed attempt. For each fixed sequence $w$ of acts let $D_w$ contain all such traces when the sequence is tried.

**Filtering identity.** For any deterministic policy $\pi$, its possible traces are exactly the members of $\bigcup_w D_w$ whose attempted acts follow $\pi$ at every observed prefix. Indeed any policy execution can be replayed as a fixed sequence, padded after stopping. Conversely any matching trace can follow the same replies under the policy by induction. Include an explicit stop act if voluntary stopping is allowed.

Thus equality of those trace sets for every fixed sequence is equivalent to equality for every such policy. For the reverse implication use policies that ignore replies. Pairing each report with its later outcome matters, as in the [two desks example](composition.md#decisions-conditional-on-a-signal). Omitting unavailable attempts would let a policy pass merely because all its failing branches disappeared.

This comparison asks about complete executions from a given initial uncertainty. [Lifting from each representative](organizations.md#representation-of-an-organization-as-one-actor) asks more. The filtering proof also needs policy-independent replies. If another party observes a public commitment to the policy and responds to that announcement, include the announcement in the history or redo the comparison.

**Unbounded time.** Equality of all possible finite prefixes preserves universal safety guarantees. For arbitrary sets of complete histories, it can lose the guarantee of an eventual response. The [common deadline test](../theory/time.md#the-deadline-implicit-in-a-guarantee) identifies exactly when this happens for an outstanding payment recorded one bit per day. This limitation concerns the set of finite prefixes alone. An exact transition quotient also gives a step-by-step lifting of paths. If every infinite path counts as an execution, one can lift the next step from each representative in turn. Further restrictions on admitted infinite paths, such as a requirement to serve a waiting request, need their own preservation test.
