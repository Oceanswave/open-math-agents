import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1

/-! Partition the last 87,066,394 quotient indices by their remainder modulo 13. Each child gives an exact subtotal. Credit: @Oceanswave. -/
namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H3_R1
open Finset OMA.S_oeis_a121571
open scoped Classical
private theorem residues (P : ℕ→Prop) (M len : ℕ) (pos : 0<M) :
    ((range len).filter P).card=∑ t∈range M,((range ((len+(M-1)-t)/M)).filter (fun i=>P (M*i+t))).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f:=fun q : ℕ=>q%M) (t:=range M) (fun q _=>mem_range.mpr (Nat.mod_lt _ pos))]
  apply sum_congr rfl
  intro t ht
  have tr:=mem_range.mp ht
  have widths (i : ℕ) : i<(len+(M-1)-t)/M ↔ M*i+t<len := by
    rw [show i<(len+(M-1)-t)/M ↔ i+1≤(len+(M-1)-t)/M by omega,Nat.le_div_iff_mul_le pos,Nat.add_mul,Nat.one_mul,Nat.mul_comm i M]
    omega
  apply card_bij (fun x _=>x/M)
  · intro x hx
    obtain ⟨mem,mod⟩:=mem_filter.mp hx
    obtain ⟨within,yes⟩:=mem_filter.mp mem
    have xl:=mem_range.mp within
    have ident:=Nat.mod_add_div x M
    have bnd:x/M<(len+(M-1)-t)/M := by
      apply (widths _).mpr
      omega
    exact mem_filter.mpr ⟨mem_range.mpr bnd,by rwa [show M*(x/M)+t=x by omega]⟩
  · intro x hx y hy eq
    have mx:=(mem_filter.mp hx).2
    have my:=(mem_filter.mp hy).2
    have a:=Nat.mod_add_div x M
    have b:=Nat.mod_add_div y M
    rw [eq] at a;omega
  · intro i hi
    obtain ⟨lim,yes⟩:=mem_filter.mp hi
    have cap:=mem_range.mp lim
    have within := (widths i).mp cap
    refine ⟨M*i+t,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr within,yes⟩,?_⟩,?_⟩
    · simp [Nat.add_mod,Nat.mod_eq_of_lt tr]
    · rw [Nat.add_comm,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt tr,Nat.zero_add]

def H1 : Prop := ((range 6697415).filter (fun j=>Rep (240*(1330644130+(13*j+0))+87))).card + ((range 6697415).filter (fun j=>Rep (240*(1330644130+(13*j+1))+87))).card + ((range 6697415).filter (fun j=>Rep (240*(1330644130+(13*j+2))+87))).card = 19964902

def H2 : Prop := ((range 6697415).filter (fun j=>Rep (240*(1330644130+(13*j+3))+87))).card + ((range 6697415).filter (fun j=>Rep (240*(1330644130+(13*j+4))+87))).card + ((range 6697415).filter (fun j=>Rep (240*(1330644130+(13*j+5))+87))).card = 19949951

def H3 : Prop := ((range 6697415).filter (fun j=>Rep (240*(1330644130+(13*j+6))+87))).card + ((range 6697415).filter (fun j=>Rep (240*(1330644130+(13*j+7))+87))).card + ((range 6697415).filter (fun j=>Rep (240*(1330644130+(13*j+8))+87))).card = 19928777

def H4 : Prop := ((range 6697415).filter (fun j=>Rep (240*(1330644130+(13*j+9))+87))).card + ((range 6697415).filter (fun j=>Rep (240*(1330644130+(13*j+10))+87))).card + ((range 6697415).filter (fun j=>Rep (240*(1330644130+(13*j+11))+87))).card + ((range 6697414).filter (fun j=>Rep (240*(1330644130+(13*j+12))+87))).card = 26556082

private theorem collect13 (C : ℕ→ℕ)
    (h1 : C 0+C 1+C 2=19964902)
    (h2 : C 3+C 4+C 5=19949951)
    (h3 : C 6+C 7+C 8=19928777)
    (h4 : C 9+C 10+C 11+C 12=26556082)
    : (∑ t∈range 13,C t)=86399712 := by
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.zero_add]
  omega

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1.H3 := by
  intro h1 h2 h3 h4
  let C := fun t : ℕ=>((range ((87066394+12-t)/13)).filter (fun j=>Rep (240*(1330644130+(13*j+t))+87))).card
  have summed:=collect13 C h1 h2 h3 h4
  exact (residues (fun i=>Rep (240*(1330644130+i)+87)) 13 87066394 (by decide)).trans summed
end OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H3_R1
