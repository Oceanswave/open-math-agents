import SplitIntervalImages
open private MinkowskiLocalSlopes.Mesh.Orbit.endpoint_signs from OrbitBracket
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh Set OMA.S_oeis_a048820 Chords Chords.BirthFan

theorem twoLower_iff_local_images {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f):
    twoLower f ↔ ∃n i:ℕ,splitCandidate n i ∧ ∀k:ℕ,
      (f^[k]) (((2*i+1:ℕ):ℝ)/2^(n+1))∈splitBand n i ∧
      (((2*i+1:ℕ):ℝ)/2^(n+1))∈(f^[k]) '' splitBand n i:=by
  constructor
  · rintro ⟨x,hx,y,hy,xy,fx,fy⟩
    obtain ⟨l,u,hl,hu,fl,fu,sl,su,bound⟩:=extrema_fibonacci_separation hf
    exact split_image_witness hf hl hu fl fu sl su
      (((bound x ⟨hx.1.le,hx.2.le⟩ fx).1.trans_lt xy).trans_le (bound y ⟨hy.1.le,hy.2.le⟩ fy).2)
  · rintro ⟨n,i,_,stay⟩
    let a:=max (5/12:ℝ) (max ((i:ℝ)/2^n) (point n i))
    let b:=min (3/7:ℝ) (min (((i:ℝ)+1)/2^n) (point n (i+1)))
    let z:=((2*i+1:ℕ):ℝ)/2^(n+1)
    have hz:z∈Icc a b:=(stay 0).1
    have la:(5/12:ℝ)≤a:=le_max_left ..
    have rb:b≤(3/7:ℝ):=min_le_left ..
    have nz:f z≠z:=by
      intro fx
      apply Orbit.left_irrational hf (x:=z) ⟨by linarith [hz.1],by linarith [hz.2]⟩ fx
      refine ⟨((2*i+1:ℕ):ℚ)/2^(n+1),?_⟩
      push_cast
      simp [z]
    obtain ⟨l,hl,u,hu,fl,fu⟩:=(nonempty_image_test hf (by linarith : 0≤a) hz.1 hz.2
      (by linarith : b≤1) nz).mpr stay
    have signs:=MinkowskiLocalSlopes.Mesh.Orbit.endpoint_signs hf
    have low:(5/12:ℝ)<l:=lt_of_le_of_ne (la.trans hl.1) (fun e=>by rw [←e] at fl;exact signs.1.ne fl)
    have high:u<(3/7:ℝ):=lt_of_le_of_ne (hu.2.trans rb) (fun e=>by rw [e] at fu;exact signs.2.ne fu.symm)
    have lu:=hl.2.trans hu.1
    exact ⟨l,⟨low,lu.trans high⟩,u,⟨low.trans lu,high⟩,lu,fl,fu⟩
#print axioms twoLower_iff_local_images
end MinkowskiSeparation.MixedGrowth
