import SturmianContactCriterion
import Mathlib.Topology.Order
import Mathlib.Topology.Compactness.Compact
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation
open Set

def survives (s : ℕ → Bool) (N : ℕ) : Prop :=
  (∀ m n : ℕ, m+n ≤ N → ∀ l k : Fin (2^n+1), ¬above n l.val (block s m n) k.val) ∧
  ∀ m : ℕ, m+8 ≤ N → Mixed s m (m+8)

def counterword (C N : ℕ) : Set (ℕ → Bool) := {s | survives s N ∧ ¬repeatWithin s C N}

theorem prefix_block {s w : ℕ → Bool} {N : ℕ} (h : ∀ i < N,s i=w i)
    (a L : ℕ) (room : a+L ≤ N) : block s a L=block w a L := by
  induction L with
  | zero=>rfl
  | succ L ih=>rw [block.eq_2,block.eq_2,ih (by omega),h _ (by omega)]

theorem transfer_counterword {C N : ℕ} {s w : ℕ → Bool} (h : ∀ i < N,s i=w i)
    (good : s ∈ counterword C N) : w ∈ counterword C N := by
  obtain ⟨⟨free,mix⟩,no⟩:=good
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro m n fit l k
    rw [←prefix_block h m n fit]
    exact free m n fit l k
  · intro m fit v
    obtain ⟨j,lo,hi,val⟩:=mix m fit v
    exact ⟨j,lo,hi,(h j (by omega)).symm.trans val⟩
  · rintro ⟨a,b,t,lt,lim,large,eq⟩
    exact no ⟨a,b,t,lt,lim,large,(prefix_block h a t (by omega)).trans (eq.trans (prefix_block h b t lim).symm)⟩

theorem closed_counterword (C N : ℕ) : IsClosed (counterword C N) := by
  let proj:(ℕ → Bool) → (Fin N → Bool):=fun s j=>s j
  have cont:Continuous proj:=continuous_pi (fun j=>continuous_apply j.val)
  have eq: counterword C N=proj ⁻¹' (proj '' counterword C N) := by
    ext w
    constructor
    · intro h;exact ⟨w,h,rfl⟩
    · rintro ⟨s,hs,same⟩
      apply transfer_counterword (s:=s) _ hs
      exact fun i hi=>congrFun same ⟨i,hi⟩
  rw [eq]
  exact (isClosed_discrete _).preimage cont

theorem survives_forever_iff : finiteRepeatTest ↔
    ∀ s : ℕ → Bool,(∀ N, survives s N) → ∀ C : ℕ, ∃ N,repeatWithin s C N := by
  constructor
  · intro test s yes C
    obtain ⟨N,works⟩:=test C
    exact ⟨N,works s (yes N).1 (yes N).2⟩
  · intro forever C
    classical
    by_contra! fail
    have live (N : ℕ) : (counterword C N).Nonempty := by
      obtain ⟨s,free,mix,no⟩:=fail N
      refine ⟨s,⟨free,mix⟩,?_⟩
      rintro ⟨a,b,t,lt,fit,sz,eq⟩
      exact no a b t lt fit sz eq
    have nested (N : ℕ) : counterword C (N+1) ⊆ counterword C N := by
      rintro s ⟨⟨free,mix⟩,no⟩
      refine ⟨⟨fun m n fit=>free m n (by omega),fun m fit=>mix m (by omega)⟩,?_⟩
      rintro ⟨a,b,t,lt,fit,sz,eq⟩
      exact no ⟨a,b,t,lt,by omega,sz,eq⟩
    obtain ⟨s,h⟩:=IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (counterword C) nested live (closed_counterword C 0).isCompact (closed_counterword C)
    have all_:=Set.mem_iInter.mp h
    obtain ⟨N,rep⟩:=forever s (fun n=>(all_ n).1) C
    exact (all_ N).2 rep

#print axioms survives_forever_iff
end MinkowskiSeparation.MixedGrowth.Chords.Rotation

