# Normative metatheory

Laws, moral codes and conventions guide conduct. They can also give people the power to change what others may or must do. A promise can create a duty, a creditor can release a debtor, and a court can settle a dispute even when its ruling is mistaken.

This project studies mathematical accounts of such **normative systems**. Two theories may describe the same rules in different terms. They may also agree on every decision we have observed and disagree about the effect of a single amendment. A **metatheory** compares the assumptions of these theories and the conclusions they entail.

**[What a register must remember](theory/connections.md)** brings the results together through one decision. A club knows it owes one bus. That settles the budget for a voucher either team can use. It can still leave the treasurer unable to make a reservation in a team's name. The difference connects the source of the duty, the evidence for it, the identity of the claimant and the information required for action.

## Preference, permission and power

Suppose a club requires teams to submit their rosters by Friday. It encourages submission by Thursday to give the organizers time to prepare. The secretary has authority to register a roster even after the deadline.

Filing on Thursday meets both standards. Filing on Friday meets only the binding one. The club therefore has a reason to prefer Thursday, although it permits either day. A team that files on Saturday breaks the rule. If the secretary registers the roster, the players are nevertheless eligible to play.

The example separates three judgments. **Preference** compares the merits of the alternatives. **Permission** determines which of them the team may choose. **Power** concerns the effect of the secretary's act. The distinctions matter even when every team files on Thursday.

## Two rules for deriving permissions

Consider two ways of deriving permissions from the club's standards. The first requires compliance with every binding standard. The second requires the best available option. Suppose Thursday ranks above Friday and both rank above Saturday.

| Days available to the team | Compliance with the deadline | Best available option |
|---|---|---|
| Friday | Friday | Friday |
| Thursday and Friday | Thursday or Friday | Thursday |
| Saturday | No permitted option | Saturday |

The first rule judges a filing against a fixed deadline. Adding Thursday to the available days cannot make a Friday filing late. The second rule compares Friday with its alternatives, so adding Thursday changes the verdict.

The deadline illustrates **independence of the menu**. Holding the team and the situation fixed, an act that meets the deadline remains permissible on every menu that contains it. An act that misses the deadline remains impermissible even when it is the only option.

A second restriction arises when the same standards also determine the ranking. Suppose one act ranks at least as high as another exactly when it meets every standard the other meets. If the second act meets all the binding standards, the first must meet them too. Permission therefore extends to every act ranked at least as high as a permissible one, including acts tied with it.

[Chapter 1](theory/systems.md#joint-representation-of-rankings-permissions-and-recognition) proves a converse. If we are free to choose the standards, these two conditions suffice to represent the entire pattern of rankings and permissions. [Chapter 4](theory/realization.md#existence-and-uniqueness-from-partial-observations) studies the more demanding case in which the standards and their meanings are specified in advance.

## From the literature to Lean

We use Lean, a proof assistant, to formalize selected ideas from the literature and check what follows when we combine them.

- **Preference.** [Van Benthem, Grossi and Liu](https://doi.org/10.1111/theo.12028) compare alternatives by the properties they satisfy. Our [Lean definition](Normative/Guidance.lean#L214-L226) compares acts by the standards they meet. If each act meets a standard the other misses, the two are incomparable.
- **Permission.** [Hansson](https://doi.org/10.1023/A:1004233913104) calls the principle that permission extends to every equally good or better act *positivity*. The [Lean proof of the converse](Normative/Scheme.lean#L117-L129) combines positivity with independence of the menu.
- **Power.** [Jones and Sergot](https://www.doc.ic.ac.uk/~mjs/publications/InstitPower.pdf) distinguish an official's power to change another person's obligations from permission to exercise that power. In a [worked example in Lean](Normative/Examples.lean#L70-L80), a judge's ruling is forbidden, yet it settles the issue and creates a duty.

The [discussion of Horton's rescue problem](research/ethics.md#the-cost-of-a-rescue) shows how much turns on the meaning of “better” when saving lives comes at great personal cost.

## The research

The [introduction](theory/README.md) develops a single example through the four chapters. Each chapter states its assumptions and gives the mathematical arguments. The [Lean library](Normative/README.md) contains computer-checked proofs of selected results.

1. [Systems and their origins](theory/systems.md). A common description of standards, conduct and institutional change allows several accounts of law, morality and convention to be compared on the same terms.
2. [Evidence, rulings and discharge](theory/cases.md). The facts of a case, the findings warranted by the record and the obligations that follow from a ruling can all differ.
3. [The identity of claims](theory/recovery.md). The amounts due under different records can place sharp bounds on how many of the same obligations persist across them.
4. [The adequacy of a representation](theory/realization.md). A summary may preserve the facts needed for a decision while losing the information needed to determine the effects of an act.

Three case studies follow the club's decisions. [Compliance and alignment](theory/alignment.md) compares a record of timely filings with the guarantee a filing service can give when the available dates change. [Responsibility for a missed inquiry](theory/responsibility.md) examines what the dispatcher could have learned and remembered. [Obligations over time](theory/time.md) follows the team's claim for reimbursement and shows why an auditor might need to compare many cases to assess a single promise.

The [research notes](research/README.md) examine alternative assumptions and [open problems](research/README.md#open-problems). The [reading list](REFERENCES.md) connects the models to work in philosophy, law and mathematics. A separate [experiment with anonymous definitions](experiment/README.md) examines how much of the intended interpretation readers could infer from the mathematics alone.

The project grew out of work on [a language for expressing rules](https://github.com/elazarg/law). The models here are independent of that language. The conclusions concern the consequences of specified assumptions. Applying them to a particular dispute requires a separate account of which rules apply, how to interpret them and which facts are established.

[Discussions](https://github.com/elazarg/normative-metatheory/discussions) · [Contributing](CONTRIBUTING.md) · [Corrections](https://github.com/elazarg/normative-metatheory/issues/new/choose)
