-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
import PackLean.Formal.Spec
import PackLean.Formal.Cases.IcoIcoC

/-- SC1: the main theorem through the chunks has exactly the type of the claim `icoinico_n02` of Formal/Spec.lean. -/
theorem sc1_icoinico : PackLean.Formal.icoinico_n02 := PackLean.Formal.Cases.IcoIcoC.icoinico_n02_proof

#print axioms sc1_icoinico
