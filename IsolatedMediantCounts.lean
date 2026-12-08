import MediantWindowCounts
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy

theorem central_predecessor {A:ℕ→ℕ} (inc:StrictMono A) {H:ℕ→ℤ} {k:ℤ}
    (empty_:∀i j,A i < j → j < A (i+1) → ¬central k (H j)) {p s:ℕ} (late:A s ≤ p) (tag:central k (H (p+1))):
    ∃i,s ≤ i ∧ A (i+1)=p+1:=by
  have unbounded (j:ℕ):j ≤ A j:=by
    induction j with
    | zero=>omega
    | succ j ih=>exact Nat.succ_le_of_lt (ih.trans_lt (inc (Nat.lt_succ_self j)))
  have hit:∃j,p+1 ≤ A j:=⟨p+1,unbounded _⟩
  let r:=Nat.find hit
  have stop:p+1 ≤ A r:=Nat.find_spec hit
  have sr:s<r:=by
    by_contra! h
    exact (not_lt_of_ge (inc.monotone h)) (by omega)
  obtain ⟨i,eq⟩:=Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  have prev:¬p+1 ≤ A i:=Nat.find_min hit (show i<r by omega)
  have cap:p+1 ≤ A (i+1):=by simpa only [eq] using stop
  refine ⟨i,by omega,le_antisymm ?_ cap⟩
  by_contra! interior
  exact empty_ i (p+1) (by omega) interior tag

theorem isolated_mediant_counts {m n L:ℕ} (mp:0 < m) (np:0 < n) (len:L=m+n) {a b k:ℤ}
    (kp:0 < k) (kl:k < (L:ℤ)) (det:k*m+1=a*L) (dual:k*n=b*L+1)
    {Q:ℕ→ℤ} {H:ℕ→ℤ} (walk:Walk k L H) (read_:∀p h:ℕ,h < L → profile k L (H p) h=subcounts Q p h)
    {A:ℕ→ℕ} (inc:StrictMono A) (hits:∀i,central k (H (A i)))
    (empty_:∀i j,A i < j → j < A (i+1) → ¬central k (H j))
    (step:∀i,A (i+1)=A i+(if H (A i)=k then m else n)) (high:Bool) (s:ℕ)
    (isolate:∀i ≥ s,let tag:=if high then k else k-1;¬(H (A i)=tag ∧ H (A (i+1))=tag)):
    ∀p ≥ A s,if high then k-1 ≤ subcounts Q p L ∧ subcounts Q p L ≤ k
      else k ≤ subcounts Q p L ∧ subcounts Q p L ≤ k+1:=by
  intro p late
  rcases mediant_window (by omega : 2 ≤ L) kp kl det walk read_ p with balanced|⟨tag,count⟩
  · rw [balanced];cases high <;> simp
  obtain ⟨i,si,eq⟩:=central_predecessor inc empty_ late tag
  let q:=if H (A i)=k then m else n
  have qp:0 < q:=by dsimp[q];split <;>omega
  have time:A i+q=p+1:=(step i).symm.trans eq
  have last:=incoming_return_count mp np len kp kl det dual read_ (A i) (hits i)
  change subcounts Q (A i+(q-1)) 1=(if H (A i)=k then 1 else 0) at last
  rw [show A i+(q-1)=p by omega] at last
  rw [last,←eq] at count
  have prev:=hits i
  have next:=hits (i+1)
  have ban:=isolate i si
  have ne:k-1 ≠ k:=by omega
  cases high <;> rcases prev with u|u <;> rcases next with v|v <;> simp [u,v,ne] at count ban ⊢ <;> omega

#print axioms central_predecessor
#print axioms isolated_mediant_counts
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy

