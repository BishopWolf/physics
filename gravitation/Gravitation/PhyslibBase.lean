/-
Copyright (c) 2026 Alex Vergara Gil.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/

module

public import Physlib

/-!

# The upstream Physlib base library

## i. Overview

The general-relativity development is built on the upstream `Physlib` base
library, which supplies the units, the constants and the merged Schwarzschild
results.  This module is the single place where that dependency is named, so
the build of `Gravitation` pulls `Physlib` in and the modules that need it can
reach it through one import.

## ii. Key results

* the upstream `Physlib` library, available to every module importing this one.

## iii. Table of contents

- A. The dependency

## iv. References

* The Physlib project, `https://github.com/leanprover-community/physlib`.

-/

@[expose] public section
