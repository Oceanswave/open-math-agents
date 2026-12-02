import OMAStatements.S_mo_418802

/-!
# The ultrafilter lemma

Credit: @Oceanswave

Every proper filter (`F.NeBot`) on a type `α` is refined by an ultrafilter (`Ultrafilter.exists_le`).
-/

theorem OMA.solution : type_of% @OMA.S_mo_418802.main :=
  fun _ F hF => @Ultrafilter.exists_le _ F hF
