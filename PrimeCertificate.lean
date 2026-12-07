import TripleSieve
import Mathlib.NumberTheory.LucasPrimality
namespace PowerfulEuclid.Three

private theorem fast_pow {p : ℕ} (a : ZMod p) (n : ℕ) : npowBinRec n a=a^n := by
  induction n with
  | zero => simp [npowBinRec_zero]
  | succ n ih => rw [npowBinRec_succ,ih,pow_succ]

private theorem occurs {q : ℕ} (qp : q.Prime) (fs : List ℕ) (ps : ∀ p∈fs,p.Prime) (dv : q∣fs.prod) : q∈fs := by
  induction fs with
  | nil => exact False.elim (qp.not_dvd_one (by simpa using dv))
  | cons p fs ih =>
    rw [List.prod_cons] at dv
    rcases qp.dvd_mul.mp dv with one|tail
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq qp (ps p (by simp))).mp one))
    · exact List.mem_cons_of_mem _ (ih (fun r h => ps r (by simp [h])) tail)

abbrev Simple := {p : ℕ // p.Prime}
def lucasCheck (p a : ℕ) (fs : List Simple) : Bool :=
  decide ((fs.map Subtype.val).prod=p-1 ∧ npowBinRec (p-1) (a:ZMod p)=1) &&
  fs.all (fun q => decide (npowBinRec ((p-1)/q.val) (a:ZMod p)≠1))
theorem fromLucas (p a : ℕ) (fs : List Simple) (ok : lucasCheck p a fs=true) : p.Prime := by
  obtain ⟨both,all⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨product,pow⟩ := of_decide_eq_true both
  apply lucas_primality p (a:ZMod p)
  · rwa [←fast_pow]
  · intro q prime div
    have ps : ∀ r∈fs.map Subtype.val,r.Prime := by
      intro r hr
      obtain ⟨s,_,rfl⟩ := List.mem_map.mp hr
      exact s.property
    have mem := occurs prime _ ps (product ▸ div)
    obtain ⟨tag,ht,rfl⟩ := List.mem_map.mp mem
    rw [←fast_pow]
    exact of_decide_eq_true (List.all_eq_true.mp all tag ht)

structure Entry where
  a : RootData
  b : RootData
  c : RootData
  factors : List Simple

def Entry.triple (z : Entry) : Triple := ⟨z.a,z.b,z.c,z.factors.map Subtype.val⟩
def Entry.good (z : Entry) := z.triple.ok
theorem Entry.decided (z : Entry) (ok : z.good=true) : ExcludesDivisor z.triple.d := by
  apply z.triple.sound ok
  intro p hp
  obtain ⟨f,_,rfl⟩ := List.mem_map.mp hp
  exact f.property

theorem entries_checked {xs : List Entry} (test : xs.all Entry.good=true) :
    ∀ z∈xs, ExcludesDivisor z.triple.d := fun z hz => z.decided (List.all_eq_true.mp test z hz)
end PowerfulEuclid.Three
