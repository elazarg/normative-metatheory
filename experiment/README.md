# Can a reader recognize a theory of rules without the names?

We took a snapshot of the Lean definitions, replaced names like `System` with labels like `D7`, and left out the explanations and theorem statements. What would a reader think the mathematics was about?

**Try it yourself** with the [anonymous file](Definitions.lean) before opening the answers. A preorder is a way to compare things. A set can stand for almost anything. What, if anything, suggests that these particular sets describe rules?

## What prompted the experiment?

Informal readings by several language models suggested that some readers recognized a theory of norms. Others saw familiar mathematical structures with several possible uses. We repeated the exercise with one tool and varied which definitions the reader could see. The numbers below cover only that repeat and its follow-up.

We ran the complete file first. The [first answer](answers/full.txt) proposed “a mathematical framework for dynamic normative systems”. It also guessed that we were trying to recover hidden rules from observations. It treated law as one possible application.

## What made the subject recognizable?

Suppose an act violates some of the rules in force. Say it is at least as good as another act if every rule it violates is also violated by the other act. That test compares **which** rules each act violates. Two acts can each break one rule and still be incomparable.

We tried that comparison in isolation and inside a model with changing situations and choices. We also tried the short model with a rule that permits only acts that meet every requirement. Each link below opens a complete, unedited response.

| What the reader saw | Two readings | Did norms feature in a leading guess about the application? |
|---|---|---|
| Just the comparison by violations | [F](answers/f.txt) · [F2](answers/f2.txt) | Neither. Both discussed how objects belong to sets. |
| The same comparison expressed through satisfied requirements | [G](answers/g.txt) · [G2](answers/g2.txt) | Neither. The mathematical interpretation was much the same. |
| The short model with neither rule | [J](answers/j.txt) · [J2](answers/j2.txt) | Neither. Both saw choice in a changing environment. |
| The short model with the permission rule alone | [H](answers/h.txt) · [H2](answers/h2.txt) | Neither. H2 included norms in a list of more speculative applications. |
| The short model with the comparison alone | [I](answers/i.txt) · [I2](answers/i2.txt) | Both, alongside explanations in terms of information or goals. |
| The short model with both | [A](answers/a.txt) · [A2](answers/a2.txt) | Both. A was already known when planning this follow-up. |

Why use G? Within the same set of rules, violating a subset is exactly the same as satisfying a superset. We can write the comparison either way. The [Lean proof](../Normative/Guidance.lean) is called `Ranking.violations_ge_iff`.

In these readings the comparison was a clue **in context**. Seeing it alone did not prompt a normative reading. Nor did any answer establish that the only possible subject was law. For example, a system of goals could produce the same ranking.

## One definition made a different point clear

The first round also included four intermediate files.

- [B](answers/b.txt) introduced general rules connecting the state of the system with choices and events.
- [C](answers/c.txt) added possible observations and data about standards. Its reader guessed that two fields represented mandatory standards and grants of authority.
- [D](answers/d.txt) differed from C by just one definition, `D12.f19`. Its reader described how **the same set** of standards could rank acts, rule some out and authorize change. It even predicted a result about combining compatible explanations.
- [E](answers/e.txt) included recovery of hidden standards and the history of how a standard came into force. Its reader proposed dynamic normative systems as the most likely application.

In A, the file provides a way to rank acts and a way to decide permission, but the model never says either rule must be used. In D, a concrete construction connects them. This distinction matters more than the guessed names.

We now make that difference explicit in the [first chapter](../theory/systems.md#what-do-the-rules-predict-together). It led us to ask which observations would disprove the proposed explanation. The answer is a [mathematical theorem](../Normative/Scheme.lean). Its proof is independent of the guesses in this experiment.

## Procedure and limits

There were **17 fresh Codex sessions and 11 distinct files**. The first round used the full file and A through E. The follow-up repeated A and used F through J twice each. We kept the filename, imports and [prompt](prompt.txt) fixed. The original file has 551 lines and predates the later theorem. The suffix 2 means the input was identical.

Each session ran Codex CLI 0.177.4 with its default model, user configuration ignored, and read-only access. Each activity log showed one command, `cat Definitions.lean`. Its output matched the intended file. Session logs are omitted. J reported a setup warning about installing system skills and completed the read and response. The logs did not identify an exact model revision.

We counted a normative interpretation when the reader included it among its best guesses for the subject, even if it gave another explanation equal weight. Simply naming a set “violations” was insufficient. This judgment involved reading the answers. The links let you assess it differently.

This is an exploratory exercise. We asked for a subject, so readers had a reason to guess. The imports still gave clues. We selected follow-up comparisons after seeing the first round. Two readings per comparison cannot tell us how often a different model or a human would reach the same conclusion. We did not test the positive wording of G inside the short model.

## Repeat a reading

From the repository root, use Python 3 to make a clean directory containing one specimen. Replace `d` with `full` or another lowercase letter from `a` to `j`.

```sh
sample=$(mktemp -d)
python3 experiment/inputs.py d > "$sample/Definitions.lean"
cat experiment/prompt.txt
```

Give an independent reader just that file and prompt. To use the same command with Codex installed and signed in, run the following in the same shell. This sends the specimen and prompt to the configured model service.

```sh
prompt="$PWD/experiment/prompt.txt"
(cd "$sample" && codex exec --ephemeral --ignore-user-config \
  --skip-git-repo-check --sandbox read-only --color never --json \
  -o response.md - < "$prompt" > run.jsonl 2> stderr.log)
cat "$sample/response.md"
```

The [generator](inputs.py) selects lines from the original snapshot. It checks each file against the [recorded SHA-256 values](digests.json), which identify the exact input bytes. After [setting up Lean](../Normative/README.md), run `lake env python3 experiment/inputs.py --check` to check all eleven inputs locally without calling a model.

[Which clues would you remove?](https://github.com/elazarg/normative-metatheory/discussions/2) · [Return to the project](../README.md)
