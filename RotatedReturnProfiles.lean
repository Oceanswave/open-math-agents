import EventualReturnOrdering
import PeriodicForbiddenFactors
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open Christoffel MinkowskiSeparation.Swaps.Distortion MinkowskiSeparation.Jump

def profileDigit (k M h t:ℤ):Bool:=decide (profile k M h (t+1)=profile k M h t)
def profileWord (k:ℤ) (M:ℕ) (h:ℤ) (d:ℕ):List Bool:=List.ofFn (fun i:Fin d=>profileDigit k M h i)

theorem profile_digit_congr {k M h v:ℤ} (mp:0 < M) (eq:h≡v [ZMOD M]) (t:ℤ):
    profileDigit k M h t=profileDigit k M v t:=by
  obtain ⟨q,hq⟩:=Int.modEq_iff_dvd.mp eq
  have same (i:ℤ):profile k M v i=profile k M h i+q:=by
    unfold profile
    rw [show v+i*k=h+i*k+M*q by linarith only [hq],Int.add_mul_ediv_left _ _ mp.ne']
  simp [profileDigit,same]

theorem digit_from_offset (k M i r:ℤ):
    profileDigit k M (r*k) i=Christoffel.digit k M (i+r):=by
  unfold profileDigit profile Christoffel.digit Christoffel.count
  congr 2 <;> ring_nf

theorem profile_to_rotate {k h r:ℤ} {M:ℕ} (mp:0 < M) (eq:h≡r*k [ZMOD (M:ℤ)]):
    ∃s:ℕ,profileWord k M h M=(word k M).rotate s:=by
  let y:=r%(M:ℤ)
  have Mpos:0<(M:ℤ):=by exact_mod_cast mp
  have yz:0≤y:=Int.emod_nonneg _ Mpos.ne'
  let s:=y.toNat
  have sr:(s:ℤ)=y:=Int.toNat_of_nonneg yz
  have sm:(s:ℤ)≡r [ZMOD (M:ℤ)]:=by rw [sr];exact Int.mod_modEq .. 
  refine ⟨s,List.ext_getElem (by simp [profileWord,word]) ?_⟩
  intro i lt rt
  rw [List.getElem_rotate,word_get]
  simp only [profileWord,List.getElem_ofFn,List.length_ofFn,word]
  change profileDigit k M h i=Christoffel.digit k M (((i+s)%M:ℕ):ℤ)
  let b:ℤ:=(((i+s)%M:ℕ):ℤ)
  have mod:b≡(i:ℤ)+s [ZMOD (M:ℤ)]:=by
    dsimp[b];push_cast;exact Int.mod_modEq .. 
  have key:(b-(i:ℤ))*k≡h [ZMOD (M:ℤ)]:=by
    have sub:b-(i:ℤ)≡(s:ℤ) [ZMOD (M:ℤ)]:=by simpa using mod.sub_right (i:ℤ)
    exact ((sub.trans sm).mul_right k).trans eq.symm
  rw [profile_digit_congr Mpos key.symm,digit_from_offset]
  congr 1
  dsimp [b];ring

theorem profile_full_trace {k h r:ℤ} {M:ℕ} (mp:0 < M) (eq:h≡r*k [ZMOD (M:ℤ)]):
    trace (matrixWord (profileWord k M h M))=trace (matrixWord (word k M)):=by
  obtain ⟨s,rot⟩:=profile_to_rotate mp eq
  rw [rot,List.rotate_eq_drop_append_take_mod,append_matrix,trace_conjugate,←append_matrix,List.take_append_drop]

#print axioms profile_to_rotate
#print axioms profile_full_trace
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy

