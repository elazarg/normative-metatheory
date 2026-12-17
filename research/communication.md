# From an event to an observer

An event can leave a trace without anyone intending to communicate. A speaker can convey a message about an event they never witnessed. A person at one date can leave a record for their future self. The same mathematics covers the recovery of information in all three cases.

## Observation, assertion and reception

An occurrence is an edge $h=(s,e,t)$ with $t\in U(s,e)$. A possible history can include many such edges. In a deterministic model the observer $p$ receives a signal $z_p(h)$, possibly the same null signal for many events and for no relevant event. For delayed observation let $z_p$ depend on the history up to inspection, including surviving traces and intervening changes. An event property $b(h)$ is recoverable from a signal iff it is constant on equal signals. A perceived signal can identify that something happened while failing to identify the actor.

A communication can have additional stages. With the history argument suppressed, write

$$
z\ \xrightarrow{\ \sigma\ }\ m\ \xrightarrow{\ L\ }\ y,
\qquad (y,r)\ \xrightarrow{\ d\ }\ x .
$$

The sender's information $z$ can include [belief and memory](belief.md). The sender selects a message $m$. The channel delivers $y$, possibly silence. The recipient uses other information $r$ to produce a response $x$. For uncertain transmission let $L(m)$ be a set of possible receptions or a probability law. A report, its delivery, opening it, and [admitting it for an issue](adjudication.md) can be different events.

For an assertion with content $P\subseteq S$ at the time of sending, truth is $s\in P$. One model of sincerity requires the sender's belief possibilities to lie in $P$. A message can be sincere and false. Fidelity of delivery concerns whether $y$ recovers $m$. Successful understanding concerns whether the recipient recovers the intended $P$, which may depend on context. Acceptance concerns the recipient's subsequent beliefs. Perfect transmission entails none of truth, sincerity or acceptance. An incidental trace needs no attribution of intent.

## Channels and guarantees

A channel $K:S\to\mathcal P(I)$ gives the **possible reports** in each situation. Require $K(s)\ne\varnothing$ and count a possible failure to receive anything as a report. The cell of $i$ is $B_K(i)=\lbrace s\mid i\in K(s)\rbrace$. Write $\mathcal B_K$ for the family of nonempty cells. The cells can overlap. This use of conditional ranges is related to [Nair's nonstochastic model](https://arxiv.org/abs/1112.3471). We need no probabilities or numerical measure of information.

For a task $L(s)\subseteq X$, write $K\models L$ if every cell admits an act in $\bigcap_{s\in B}L(s)$. Thus a response to the report can meet the task in every situation. Using a deterministic view $v$ amounts to $K(s)=\lbrace v(s)\rbrace$.

**Comparison.** Channel $K$ can handle every task that $D$ can handle if and only if

$$
\forall B\in\mathcal B_K\ \exists A\in\mathcal B_D,\qquad B\subseteq A.
$$

An act that works on $A$ works on $B$. For necessity use just one task. Ask for a possible $D$ report at the true situation, so $L(s)=D(s)$. With $D$ one can echo the report. With $K$ a correct answer on $B$ names a $D$ cell containing $B$. This proof uses as many response labels as $D$ has reports. [Chapter 4](../theory/realization.md#overlapping-reports) gives the finer comparison when the number of available acts is bounded.

**Transmission.** Suppose a second channel $R$ receives only the report. The reports after both stages are $\bigcup_{i\in K(s)}R(i)$. Every original cell is contained in a later cell. Choose any $j\in R(i)$ and every situation that could produce $i$ can produce $j$. Consequently transmission alone cannot add a guaranteed ability. Equality for all tasks holds precisely when each later cell also fits inside some original cell. This permits redundant messages to disappear. It need not recover the actual earlier message. For example, two coin faces unrelated to $s$ can be replaced by a blank with no loss on tasks about $s$.

The [later self](capacity.md#messages-to-a-later-self) can receive both a stored report and a fresh cue. The cue supplies a second input, so the conclusion about transmission alone no longer applies.

## An observed response

Suppose the dispatcher chose $x_0$ on report $i_0$. We want to predict the result of switching to channel $K$ while keeping the response rule $\pi$ fixed. Assume the report labels keep their meaning and that the actor responds only to the report. If the actor also remembers which channel was used, include that fact in the report. Let $T_i=\bigcap_{s\in B_K(i)}L(s)$ with $T_i=X$ on impossible reports.

| Inference from $\pi(i_0)=x_0$ | Exact condition |
|---|---|
| Some consistent rule succeeds everywhere under $K$ | $K\models L$ and $x_0\in T_{i_0}$ |
| Every consistent rule succeeds everywhere under $K$ | $x_0\in T_{i_0}$ and $T_i=X$ for every $i\ne i_0$ |

For the first row, set the observed response and choose from the other intersections. For the second, every act at an unobserved label extends to a rule consistent with the observation. The comparison allows every function to $X$. If the code, physical constraints or further evidence restrict the responses, one must quantify over the remaining rules.

The distinction matters for the [missed call](../theory/responsibility.md#a-rule-for-tracing-a-failure). A working plan can exist even if the dispatcher would have ignored the reply. The [Lean proofs](../Normative/Channel.lean) cover channels, transmission and both rows.

## The minimum number of messages

Fix finite sets of histories and possible answers. At history $s$ the sender has $z(s)$, the recipient has $r(s)$ and acceptable answers are $A(s)$. The sender sends one noiseless message $c(z)$ without knowing anything else. For a given $c$, some decoder succeeds everywhere iff for every realized pair $(m,i)$,

$$
\bigcap_{s:\ c(z(s))=m,\ r(s)=i} A(s)\ne\varnothing .
$$

This is exactly the [dependence test](constructions.md#1-dependence-on-a-view). A decoder must choose from each intersection and any such choices suffice. With noise use all histories that can give the received pair. The test also shows when no message can work, even if the sender transmits everything they know.

**Unique answers.** Write $A(s)=\lbrace a(s)\rbrace$. Join two sender signals by an edge if they occur with the same recipient information but require different answers. Allow a loop. A loop means impossibility. Otherwise the fewest messages is the graph's chromatic number. Endpoints of an edge must receive distinct messages. Conversely a proper coloring makes the required answer unique given color and recipient information. This is a finite, single-use version of [zero-error coding with side information](https://arxiv.org/abs/2211.03649). With multiple acceptable answers, pairwise checks can fail. The three sets $\lbrace1,2\rbrace,\lbrace2,3\rbrace,\lbrace1,3\rbrace$ intersect pairwise but share no answer.

When the sender knows the situation and the receiver must set priorities before learning which acts will be available, the [minimum number of messages](alignment.md#the-minimum-number-of-reports) is the width of the inclusion order on permission sets.

**Timing.** A witness sees two binary features with all four pairs possible. Later a questioner selects one of the features. To answer either question from a previously sealed record requires four messages. Any two pairs differ at a coordinate the questioner might select. If the witness knows the question before encoding, two messages suffice. This is also a [memory lower bound](capacity.md) when the sender and recipient are the same individual at different dates.

## When only performance matters

For finite probabilistic signals suppose $y$ is obtained from $z$ by a fixed stochastic channel independent of the underlying facts given $z$. A recipient observing $z$ can simulate that channel and then any randomized response to $y$. Thus every attainable distribution of responses conditional on facts remains attainable, so optimal expected payoff cannot increase through this loss of information. This is the elementary direction of [Blackwell's comparison of experiments](https://tamuz.caltech.edu/teaching/info.pdf). The simulation presumes time, randomization and the ability to implement the response. A simpler display can help a [bounded recipient](capacity.md) even when it discards detail.
