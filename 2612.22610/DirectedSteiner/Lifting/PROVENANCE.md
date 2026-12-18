# The index lifting proof

This directory adapts the [CslibFrontier formalization at 7c25159](https://github.com/cslib-community/cslib-frontier/tree/7c25159ebb6c524deab1ccb0128ec99b9b4c1baf/CslibFrontier/Computability/Communication/Lifting/DagLifting) of the [Garg–Göös–Kamath–Sokolov lifting theorem](https://theoryofcomputing.net/articles/v016a013/). The original files credit their authors. The Apache 2.0 license and upstream notices accompany these files.

Imports use local paths and Mathlib for Lean 4.37.0. Init, Gadget and Defs retain the initialization, index gadget and binary triangle DAG needed by this proof. ErrorSets generalizes the answer relation beyond CNF search. Lifting introduces a strategy on small sets of coordinates and realizes a completion escaping the answer at a leaf. It retains the density, error and descent arguments from Karn Seth's proof.

The local bridge ranks the real weights of each gate on its finite domain and topologically orders the gates. ParityStrategy constructs the strategy using positive mass. WidthGame, WidthStrategy and LiftIndex give a second construction directly from the project's general conjunction width definition. The proof archive includes the original modules, their hashes and the local changes for independent comparison.
