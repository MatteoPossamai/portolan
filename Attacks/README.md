# Known attacks

Mistakes in the definitions of [UC](../Portolan/UC/README.md) that we found and fixed. Each file
replays one, and proves that it does not work anymore. If a change brings it back, the build fails.

Run everything:

```shell
./scripts/check.sh
```

| File | The attack | What stops it |
| --- | --- | --- |
| [WaitingZ](WaitingZ.lean) | Z wastes messages, to see which world is slower | no step limit (`prRun`) |
| [SilentMachine](SilentMachine.lean) | Z sees which machine was silent | silence has no name (`outgoing`) |
| [ForgedSender](ForgedSender.lean) | the attacker writes in the name of a party | the real sender is stamped (`outgoing`) |
| [DirectChannel](DirectChannel.lean) | machines talk where there is no channel | `allowed` |
| [NoAnswer](NoAnswer.lean) | "Z answers 0" and "Z never answers" count as equal | both answers are compared (`UCRealizes`) |

## Add an attack

1. Add a file here **before** the fix. The build picks up every file in this folder.
2. State the attack as a `theorem`, not as an `#eval`: an `#eval` never fails the build.
3. Check that the file fails with the bug, and passes after the fix.
4. Add a row to the table.

If a file fails later, fix the code. Change the attack only if the definition changed on purpose.

## Limits

- Only known attacks are here. A passing check does not mean that there are no others.
- Most theorems are about one concrete example, not about every protocol.
