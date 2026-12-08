import DistortedLoopSecants
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open Christoffel MinkowskiSeparation.Jump MinkowskiSeparation.Swaps.Distortion Set
open MinkowskiLocalSlopes.Mesh Swap OMA.S_oeis_a048820
noncomputable section

structure ReturnTiles (s:ℕ→Bool) (A:ℕ→ℕ) (upper:ℕ→Bool) (m n:ℕ) (U D:Word):Prop where
  step:∀i,A (i+1)=A i+(if upper i then m else n)
  tile:∀i,digitsMatrix s (A i) (if upper i then m else n)=(if upper i then U else D)

theorem schedule_tiles {s:ℕ→Bool} {H:ℕ→ℤ} {k:ℤ} {m n b:ℕ} (mp:0 < m) (np:0 < n)
    (read_:∀r t:ℕ,t < m+n → profile k (m+n:ℕ) (H r) t=subcounts (zeroPrefix s) r t)
    (hits:∀i,central k (H (visits H k m n b i))):
    let A:=visits H k m n b
    ReturnTiles s A (fun i=>decide (H (A i)=k)) m n
      (matrixWord (profileWord k (m+n) k m)) (matrixWord (profileWord k (m+n) (k-1) n)):=by
  intro A
  refine ⟨fun i=>by simp [A,visits],?_⟩
  intro i
  by_cases eq:H (A i)=k
  · simp only [decide_eq_true_eq,if_pos eq]
    apply actual_profile_matrix
    intro t ht;simpa only [eq] using (read_ (A i) t (by omega)).symm
  · have d: H (A i)=k-1:=(hits i).resolve_right eq
    simp only [decide_eq_true_eq,if_neg eq]
    apply actual_profile_matrix
    intro t ht;simpa only [d] using (read_ (A i) t (by omega)).symm

theorem ReturnTiles.one {s:ℕ→Bool} {A:ℕ→ℕ} {upper:ℕ→Bool} {m n:ℕ} {U D:Word}
    (h:ReturnTiles s A upper m n U D) (i:ℕ):
    digitsMatrix s (A i) (A (i+1)-A i)=U ∨ digitsMatrix s (A i) (A (i+1)-A i)=D:=by
  rw [h.step,Nat.add_sub_cancel_left,h.tile]
  split <;>simp

theorem ReturnTiles.mixed {s:ℕ→Bool} {A:ℕ→ℕ} {upper:ℕ→Bool} {m n:ℕ} {U D:Word}
    (h:ReturnTiles s A upper m n U D) (i:ℕ) (mix:upper i≠upper (i+1)):
    A (i+2)=A i+(m+n) ∧ digitsMatrix s (A i) (m+n)=(if upper i then U.merge D else D.merge U):=by
  have one:=h.step i
  have two:=h.step (i+1)
  change A (i+2)=_ at two
  have a:=h.tile i
  have b:=h.tile (i+1)
  cases x:upper i <;> cases y:upper (i+1) <;> simp [x,y] at mix one two a b ⊢
  · refine ⟨by omega,?_⟩
    rw [Nat.add_comm m n,digits_join,←one,a,b]
  · refine ⟨by omega,?_⟩
    rw [digits_join,←one,a,b]

theorem visit_future {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (unit:x∈Ico (0:ℝ) 1)
    (fx:f x=x) (nd:Nondyadic x) {T m n:ℕ} {A:ℕ→ℕ} {upper:ℕ→Bool} {U D:Word}
    (tiles:ReturnTiles (fun t=>bit x (T+t)) A upper m n U D) (inc:StrictMono A)
    (uf:Floor 1 U) (df:Floor 1 D) (ud:determinant U=1) (dd:determinant D=1) (u:LoopEigen U) (d:LoopEigen D):
    ∀i,param (cellAt x (T+A i)) x∈Icc (min u.ray d.ray) (max u.ray d.ray):=by
  let z:=fun i=>param (cellAt x (T+A i)) x
  apply tiled_future_in_cone uf df ud dd u d z (fun i=>(tail_positive hf unit fx nd _).le)
  intro i
  have h:=actual_projects hf unit fx nd (T+A i) (A (i+1)-A i)
  rw [Nat.add_assoc,Nat.add_sub_of_le (inc.monotone i.le_succ)] at h
  have opts:=tiles.one i
  simp only [digits_shift] at opts
  rcases opts with eq|eq
  · exact Or.inl (eq ▸ h)
  · exact Or.inr (eq ▸ h)

theorem visit_past {x:ℝ} (xp:0≤x) {T m n j:ℕ} {A:ℕ→ℕ} {upper:ℕ→Bool} {U D:Word}
    (tiles:ReturnTiles (fun t=>bit x (T+t)) A upper m n U D) (inc:StrictMono A)
    (uf:Floor 1 U) (df:Floor 1 D) (ud:determinant U=1) (dd:determinant D=1)
    (u:LoopEigen (transposeLoop U)) (d:LoopEigen (transposeLoop D)) {α:ℝ}
    (small:6 < m+n) (lo:1≤6*α) (hi:6*α≤5) (legal:shortCounts α (zeroPrefix (fun t=>bit x (T+t))) (m+n))
    (i:ℕ) (late:A 0+6*(j+1)≤A i):
    ∃e:V,0<e.1 ∧ rowSlope e∈Icc (min u.ray d.ray) (max u.ray d.ray) ∧ cone (distortion j) e (boxRow (cellAt x (T+A i))):=by
  obtain ⟨ws,tags,product⟩:=product_between_boundaries inc tiles.one 0 i
  simp only [Nat.zero_add,digits_shift] at product
  have h:=common_fixed_past xp T (A 0) (A i-A 0) j small lo hi legal (by omega) uf df ud dd u d ws tags product
  rwa [Nat.add_assoc,Nat.add_sub_of_le (show A 0 ≤ A i by omega)] at h

#print axioms schedule_tiles
#print axioms ReturnTiles.mixed
#print axioms visit_future
#print axioms visit_past
end
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy

