# law-lean-core

A small Lean 4 library for writing a country's law as code a computer can check. No Mathlib, so it builds in
minutes.

It is shared by:
- [rsa-lean](https://github.com/Zaangazowanie/rsa-lean), the Constitution of South Africa: <https://rsalean.michaelponcana.com>
- the Botswana project at <https://bwlean.michaelponcana.com>

| Module | What it gives you |
|---|---|
| `LawLean.Text` | Words as one big number. `law!"..."` and `key!"s36"` literals. `has` (are these exact words at this place?) and `splice`, both fast in the kernel. |
| `LawLean.Code` | Provisions, references and `Code.allOk`: every reference resolves and is quoted from the text. |
| `LawLean.History` | Days as `yyyymmdd`, amendment Acts as dated `Change`s, and exact `Edit`s with `replaysTo`, which proves an Act's edits turn the old text into the new one. |
| `LawLean.Majority` | Thresholds ("75 per cent of its members", "two thirds"), the votes needed in a house of `n`, and `atLeast`, the order from strictest down. |

Every check is a `Bool` function, proved with `decide +kernel`, so a statement is either checked by Lean's
kernel or the build fails.

## Use it

```toml
[[require]]
name = "LawLean"
git = "https://github.com/Zaangazowanie/law-lean-core"
rev = "main"
```

Toolchain: `leanprover/lean4:v4.36.0`.

The idea of packing text into one number for fast kernel checks comes from
[Leanvidhan](https://github.com/Kuberwastaken/leanvidhan) by Kuber (Apache-2.0), which did this for India's
Constitution. This code is our own and is MIT-licensed.

This is a formal model of legal text. It is not legal advice.
