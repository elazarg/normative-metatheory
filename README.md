# Normative metatheory

**How can a referee make the wrong call and still decide the game?**

Imagine a league where the referee's decision is final. The ball stays inside the line. From the referee's angle it looks out. The referee calls it out, and play restarts.

Three questions have different answers. Did the ball go out? Was the call reasonable given what the referee saw? Did the call settle what happens next? A theory that gives us only the final score loses the distinction.

This project compares ways of describing **normative systems**. These include laws, moral codes, conventions and the rules of a game. *Normative* means that we ask what someone may, must or has the power to do. *Metatheory* means that we study what different accounts assume, where they agree, and what evidence could tell them apart.

[Start with examples](theory/README.md) · [Explore the research](research/README.md) · [Browse references](REFERENCES.md) · [Check the proofs](Normative/README.md) · [Join the discussion](https://github.com/elazarg/normative-metatheory/discussions)

## One example you can test

A club requires teams to file their roster by Friday. It encourages teams to file by Thursday. The secretary has authority to register late rosters.

| Filing day | Meets the deadline? | Meets the earlier target? | Can the secretary register it? |
|---|---|---|---|
| Thursday | Yes | Yes | Yes |
| Friday | Yes | No | Yes |
| Saturday | No | No | Yes |

Thursday is better than Friday. Both are permitted. Filing on Saturday breaks the rule, yet the filing can still take effect.

Now change the club's rule. Teams must file on the **best day available**. When only Friday is available, filing then is permitted. Offer Thursday as well, and Friday ceases to be permitted. A single extra option separates the two theories.

[Chapter 1](theory/systems.md#what-do-the-rules-predict-together) proves exactly when a ranking and a set of permissions can come from one collection of standards under the first rule. It also shows how little we can infer about authority when we are free to invent the grants of power after seeing the results.

## What would you like to know?

| Question | Where to look |
|---|---|
| What might distinguish law from morality or a convention? | [Sources, practices and powers](theory/systems.md#what-could-make-a-system-law) |
| Can the same person be judge and witness? | [Who fills each role](research/participation.md) and [what information the judge may use](research/adjudication.md#when-the-judge-saw-the-event) |
| When does a second witness add evidence? | [Two scouts, one report and the effect of copying](research/belief.md#when-do-two-reports-count-twice) |
| When does a ruling create an obligation? | [The record, the decision and its effects](theory/cases.md) |
| Do two promises require two deliveries? | [What performance can reveal](theory/recovery.md) |
| What can a summary safely leave out? | [What a representation preserves](theory/realization.md) |
| Can a reader recognize the subject from anonymous mathematics? | [The blind reading experiment](experiment/README.md) |

## How to read the results

The [four chapters](theory/README.md) make one connected argument. The [research notes](research/README.md) explore alternative assumptions and [open problems](research/README.md#questions-within-scope). The [Lean library](Normative/README.md) checks selected proofs by computer. You can read the examples and chapters without installing anything.

The project grew out of work on [a language for expressing rules](https://github.com/elazarg/law). The mathematics stands on its own. Each result is conditional on the stated assumptions. Choosing a just rule, finding out what happened, or interpreting an actual dispute requires further judgment.

**A useful contribution can be a small case.** [What would distinguish a law from a club rule?](https://github.com/elazarg/normative-metatheory/discussions/1) Describe two accounts that agree until you change one fact. You can also [ask a question](https://github.com/elazarg/normative-metatheory/discussions) or [report an error](https://github.com/elazarg/normative-metatheory/issues/new/choose). [How to contribute](CONTRIBUTING.md)
