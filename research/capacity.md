# Memory, retrieval and capacity for a decision

A person's ability to perform a task can depend on the time and assistance available. We hold those conditions fixed when describing the range of possible performances. A person's actual choice, their [power to bind someone](roles.md), and a legal determination of capacity are separate observations. The distinction draws on [decision-making capacity](https://plato.stanford.edu/entries/decision-capacity/) and the [distinction between mental and legal capacity](https://documents.un.org/api/symbol/access?l=en&s=CRPD%2FC%2FGC%2F1&t=pdf#page=3). The examples are mathematical models of particular abilities.

## Observation, retention and retrieval

Let $h$ be the sequence of local signals and acts so far. Include clock readings only when experienced. In a deterministic model let $m(h)$ be an internal store, $c$ a cue and $u(h,c)=r(m(h),c)$ the accessible information. The store evolves by $m(hz)=\delta(m(h),z)$ on an additional input $z$, including the act of retrieval if it changes the store. The same equations describe a searchable archive. In a case with changing personnel a record may persist across a change of individual.

- [Perfect recall](https://www.cs.cornell.edu/home/halpern/papers/sbfull.pdf#page=9) of this local history requires $h$ recoverable from the present state. A stored distinction can still be inaccessible to a specified cue.
- For a fact $b(h)$, retention means $b$ factors through $m$. Access under a fixed cue means it factors through $u(\cdot,c)$. The second implies the first. A store holding two bits with a cue exposing only the first separates them.
- With a set of cues, access to a fact by **one** suitable cue and access after a sequence of queries differ. Reading either bit once cannot settle parity. Reading both suffices if the first read preserves the second bit and the first answer is remembered.

Sending information to a later self is the [communication problem](communication.md#the-minimum-number-of-messages) with memory as the message. A dated document or another witness can supply side information. If retrieval takes time or changes the available evidence, use an [inquiry policy](inquiry.md).

## Messages to a later self

Take two dates and one person. A history $h$ fixes the earlier observation $v(h)$, the later cue $c(h)$ and a fact $a(h)$ the person needs at the later date. A channel $D$ lists the possible readings of the earlier observation at the later date. It can combine writing, storage and retrieval by [successive transmission](communication.md#channels-and-guarantees). Allow erasure as one possible reading. The person now has $(j,c(h))$ with $j\in D(v(h))$.

**Retrieval test.** The later self can recover $a$ exactly if and only if

$$
c(h)=c(k)\quad\text{and}\quad D(v(h))\cap D(v(k))\ne\varnothing
\quad\Longrightarrow\quad a(h)=a(k).
$$

A shared reading and cue force the same answer. Conversely, on receiving a pair take the answer from any compatible history. The condition ensures agreement. This argument applies to an internal memory and to a note one leaves for oneself. If the cue also affects what can be retrieved, use the appropriate $D_c$ on each class of equal cues.

- Set $a=v$ to test **recall of a particular observation**. If an earlier channel could give several reports, include the report actually received in $h$. The ability to reconstruct *some* report consistent with the world is weaker.
- Let $v$ be the entire experienced history up to the earlier date to test recall of that history. Decide explicitly whether the clock, the person's own actions and failed attempts to retrieve an answer are recorded.
- Set $a$ to a fact at the later date to test whether the old information still answers the question. In the [two-gate example](../theory/responsibility.md#a-message-to-a-later-self) write $h=(b,d)$ for the earlier and later gates. Take $v=b$, $c=[b\ne d]$ and $a=d$. Accurate memory plus the change notice suffices. Either source alone leaves both destinations possible.

There is a further distinction between **recovery and transmission**. A cue that simply announces $v(h)$ makes the test pass even if the store was erased. To isolate what the record contributes, compare the task with and without access to it, keeping the cue fixed. For a rule requiring the person to keep a record, the act of recording itself is part of the history. Success at the later task cannot establish that earlier act.

[Lean retrieval test](../Normative/Channel.lean) · [Moving between gates](../Normative/Dispatch.lean)

## Minimum memory for a task

Fix an input alphabet and a required answer $a(h)$ at every finite history. It may itself be the vector of answers to all currently possible queries. Include an unavailable answer if the task calls for one. Define

$$
h\equiv k\quad\Longleftrightarrow\quad
a(hw)=a(kw)\text{ for every finite continuation }w,
$$

including the empty continuation. **The least number of states of a deterministic store with a fixed update and readout is the number of equivalence classes.** Equal stored states stay equal after every continuation and must give equal answers. Conversely store the class of $h$ and send it to the class of $hz$ on input $z$. This is well defined by applying the test to continuations beginning with $z$. The empty continuation gives the readout. This is the [Myhill–Nerode argument](https://web.stanford.edu/class/archive/cs/cs103/cs103.1256/guide_to_myhill_nerode) for the [smallest sufficient summary](interfaces.md#sufficient-information-for-a-family-of-observations).

For example, before an inquiry asks which incident happened first, all files might display just “pending”. They cannot share a state if the same later query would require different answers. A static summary of the current display misses this lower bound.

## Capacity as a family of feasible tasks

For a task let $A(h)$ give acceptable responses on each test history. Let $\Pi$ be the set of feasible response policies under the stated memory, time, assistance and communication constraints. An example takes all stores with at most $k$ states, specified available cues and at most $b$ retrievals. Capacity in this model means

$$
\exists \pi\in\Pi\quad\forall h,\qquad\pi(h)\in A(h).
$$

Choosing a different strategy for each hidden history would grant access to the answer. For all policies on a given view this reduces to the [dependence test](constructions.md#1-dependence-on-a-view). Restricted policies add a genuine constraint. Compare two supports by inclusion of the tasks they enable. Neither a single success nor a single mistake identifies that set.

| Ability under examination | One task across variations |
|---|---|
| Understand | Match differently worded descriptions to the same specified consequences and distinguish changed consequences |
| Retain | Answer the same question after a specified delay and intervening signals |
| Apply to oneself | Identify which described consequences affect the person under varying role assignments |
| Weigh | Select a maximal option under the person's own stated comparison as options vary |
| Communicate | Convey each possible intended choice through the available medium so the recipient can recover it |

Supplying a readable summary can change retention requirements. An alternative output channel can remove an expression barrier. Neither intervention changes the person's preferences by definition in these examples. Requiring one feasible policy across several tasks is stronger than checking them separately when they compete for resources. No assessment of legal status or of the wisdom of the choice follows from this model alone.
