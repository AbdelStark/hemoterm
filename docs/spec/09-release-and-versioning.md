# 09 Release and versioning

## Version numbers

Semantic versioning. While the major version is 0, a minor release may break any surface marked so in [02-public-api](02-public-api.md#surfaces), and a patch release breaks nothing. All packages share one version.

| Milestone | Tag |
|---|---|
| M1 to M4 | `v0.1.0-alpha.1` to `v0.1.0-alpha.4` |
| M5 | `v0.1.0` |

## Versioned surfaces

| Surface | Compatible change | Needs a new schema version |
|---|---|---|
| Session, trace | None; programs write them and old readers must not guess | Any new kind or field |
| Configuration, policy, extension, scenario | None for old readers, since unknown fields are errors. New readers accept old files | A changed meaning |
| Events, benchmark results, diagnostics | New fields and event types | Removed or changed fields |
| Lean model | None | Any change of output raises `spec/VERSION` |

New readers must read session files of the previous minor version, or `hemoterm session` must convert them. Session files are user data and are never dropped silently.

## Deprecation

A command, option or field is announced as deprecated in the changelog and warns for one minor version before removal. This applies from `v0.1.0` on.

## Changelog

`CHANGELOG.md` has sections Added, Changed, Fixed, Removed and Security for each version. A pull request that changes a surface adds an entry. An entry names the surface and what a user has to do.

## Procedure

[RFC-0019](../rfcs/RFC-0019-ci-and-release.md#release) defines jobs and steps. The release checklist additionally records the manual checks of [07-testing-strategy](07-testing-strategy.md#live-smoke-test), the terminal survey and open RISK items.

## Upgrades of pinned tools

An upgrade of Blood, Lean or a sibling project is a pull request of its own. For Blood it lists changed refusal codes, regenerates nothing under `spec/`, and shows benchmark results before and after.

## Contributing

`CONTRIBUTING.md` explains setup, the gate commands, the change isolation rule and how to propose an RFC change. A decision recorded in an RFC changes by editing the RFC in the same or an earlier pull request. A replaced RFC gets the status "Superseded by".

## License

Apache License 2.0, in `LICENSE`. `NOTICE` lists third-party material: the tables made from Unicode data, and the fonts. Contributions are accepted under the same terms.
