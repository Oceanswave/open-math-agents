import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H3_R1

/-! Expose the exact representation cardinality of each arithmetic progression in this subtotal. Credit: @Oceanswave. -/
namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H3_R1_H3_R1
open Finset OMA.S_oeis_a121571
open scoped Classical

def H1 : Prop := ((range 6697415).filter (fun j=>Rep (240*(1330644130+(13*j+6))+87))).card=6666680

def H2 : Prop := ((range 6697415).filter (fun j=>Rep (240*(1330644130+(13*j+7))+87))).card=6648610

def H3 : Prop := ((range 6697415).filter (fun j=>Rep (240*(1330644130+(13*j+8))+87))).card=6613487

private theorem add_counts {v6 v7 v8 : ℕ} (p6 : v6=6666680) (p7 : v7=6648610) (p8 : v8=6613487) : v6+v7+v8=19928777 := by omega

theorem main : H1 → H2 → H3 → OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H3_R1.H3 := by
  intro h1 h2 h3
  exact add_counts (v6:=((range 6697415).filter (fun j=>Rep (240*(1330644130+(13*j+6))+87))).card) (v7:=((range 6697415).filter (fun j=>Rep (240*(1330644130+(13*j+7))+87))).card) (v8:=((range 6697415).filter (fun j=>Rep (240*(1330644130+(13*j+8))+87))).card) h1 h2 h3
end OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H3_R1_H3_R1
