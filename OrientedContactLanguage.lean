import PalindromicContactLanguage
namespace MinkowskiSeparation.Swaps.Distortion
open MinkowskiSeparation.Jump MinkowskiSeparation.MixedGrowth MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiSeparation.MixedGrowth.Chords.Swap MinkowskiLocalSlopes.Mesh
open OMA.S_oeis_a048820 Set

theorem oriented_exclusions {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (seed:x∈Ioo (5/12:ℝ) (3/7)) (fx:f x=x)
    (contact:IsLocalMax (fun t=>f t-t) x ∨ IsLocalMin (fun t=>f t-t) x):
    ∃ flip:Bool,∃ N:ℕ,∀ j≥N,∀ v:List Bool,v.reverse=v →
      ¬reads (fun i=>if flip then !(bit x i) else bit x i) j (forbiddenWord v):=by
  have h:x∈Ioo (0:ℝ) (1/2):=⟨by linarith [seed.1],by linarith [seed.2]⟩
  have nd:Nondyadic x:=fun n i=>Orbit.no_left_dyadic hf h fx n i
  have un:x∈Ico (0:ℝ) 1:=⟨h.1.le,by linarith [h.2]⟩
  rcases contact with peak|low
  · exact ⟨false,all_palindromic_exclusions hf un fx nd peak⟩
  · have ref:f (1-x)=1-x:=by rw [hf.2.2.2.1 x ⟨un.1,un.2.le⟩,fx]
    have wide:x∈Icc (1/4:ℝ) (3/4):=⟨by linarith [seed.1],by linarith [seed.2]⟩
    have E:=all_palindromic_exclusions hf ⟨by linarith [un.2],by linarith [h.1]⟩ ref
      (nondyadic_reflect un.1 nd) (reflected_maximum hf wide fx low)
    have id:bit (1-x)=fun i=> !(bit x i):=funext (reflected_bit ⟨un.1,un.2.le⟩ nd)
    rw [id] at E
    exact ⟨true,E⟩

#print axioms oriented_exclusions
end MinkowskiSeparation.Swaps.Distortion

