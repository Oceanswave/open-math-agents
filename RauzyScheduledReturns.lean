import RauzyLabelCutoff
import AffineExtremalCoordinates
import SupportedRationalCycles
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy

def visits (H:ℕ→ℤ) (k:ℤ) (m n b:ℕ):ℕ→ℕ
  | 0=>b
  | i+1=>let v:=visits H k m n b i; v+if H v=k then m else n

theorem visit_schedule {k L a:ℤ} {m n:ℕ} (kp:0<k) (kl:k<L) (mp:0 < m) (np:0 < n)
    (len:L=(m:ℤ)+n) (det:k*(m:ℤ)+1=a*L)
    {H:ℕ→ℤ} (walk:Walk k L H) (b:ℕ) (start:central k (H b)):
    let A:=visits H k m n b
    (∀i,central k (H (A i))) ∧ StrictMono A ∧
      ∀i j,A i<j → j<A (i+1) → ¬central k (H j):=by
  let A:=visits H k m n b
  have step (i:ℕ):A (i+1)=A i+(if H (A i)=k then m else n):=rfl
  have next (i:ℕ) (hit:central k (H (A i))):
      central k (H (A (i+1))) ∧ ∀j,A i<j → j<A (i+1) → ¬central k (H j):=by
    obtain ⟨r,tag,new_,between⟩:=exact_return_walk kp kl mp np len det walk _ hit
    have dist:A (i+1)=A i+r:=by
      rcases tag with ⟨eq,rfl⟩|⟨eq,rfl⟩
      · simp [step,eq]
      · rw [step,if_neg (show H (A i)≠k by omega)]
    rw [dist]
    refine ⟨new_,fun j lo hi=>?_⟩
    have apply_:=between (j-A i) (by omega) (by omega)
    rwa [Nat.add_sub_of_le lo.le] at apply_
  have all_ (i:ℕ):central k (H (A i)):=by
    induction i with
    | zero=>exact start
    | succ i ih=>exact (next i ih).1
  refine ⟨all_,strictMono_nat_of_lt_succ ?_,fun i=>(next i (all_ i)).2⟩
  intro i
  change A i<A (i+1)
  rw [step];split <;>omega

theorem shifted_label_order {x:ℝ} (xp:0≤x) (T:ℕ) {k a:ℤ} {m L:ℕ} (kp:0<k) (kl:k<(L:ℤ))
    (det:k*(m:ℤ)+1=a*(L:ℤ)) {H:ℕ→ℤ}
    (read_:∀b t:ℕ,t<L → profile k L (H b) t=subcounts (zeroPrefix (fun j=>bit x (T+j))) b t)
    {i j:ℕ} (u:H i=k) (d:H j=k-1):suffixValue x (T+i)<suffixValue x (T+j):=by
  have same:(fun j=>bit x (T+j))=bit (suffixValue x T):=funext (fun j=>(suffix_bit xp T j).symm)
  rw [same] at read_
  have pos:0 ≤ suffixValue x T:=sub_nonneg.mpr (cell_address xp T).1
  simpa only [suffix_compose xp] using suffix_label_order pos kp kl det read_ u d

#print axioms visit_schedule
#print axioms shifted_label_order
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy

