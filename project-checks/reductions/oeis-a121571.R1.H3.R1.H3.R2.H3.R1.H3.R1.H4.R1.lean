import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H3_R1

/-! Expose the exact representation cardinality of each arithmetic progression in this subtotal. Credit: @Oceanswave. -/
namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H3_R1_H4_R1
open Finset OMA.S_oeis_a121571
open scoped Classical

def H1 : Prop := ((range 6697415).filter (fun j=>Rep (240*(1330644130+(13*j+9))+87))).card=6597485

def H2 : Prop := ((range 6697415).filter (fun j=>Rep (240*(1330644130+(13*j+10))+87))).card=6629343

def H3 : Prop := ((range 6697415).filter (fun j=>Rep (240*(1330644130+(13*j+11))+87))).card=6665725

def H4 : Prop := ((range 6697414).filter (fun j=>Rep (240*(1330644130+(13*j+12))+87))).card=6663529

private theorem add_counts {v9 v10 v11 v12 : ℕ} (p9 : v9=6597485) (p10 : v10=6629343) (p11 : v11=6665725) (p12 : v12=6663529) : v9+v10+v11+v12=26556082 := by omega

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H3_R1.H4 := by
  intro h1 h2 h3 h4
  exact add_counts (v9:=((range 6697415).filter (fun j=>Rep (240*(1330644130+(13*j+9))+87))).card) (v10:=((range 6697415).filter (fun j=>Rep (240*(1330644130+(13*j+10))+87))).card) (v11:=((range 6697415).filter (fun j=>Rep (240*(1330644130+(13*j+11))+87))).card) (v12:=((range 6697414).filter (fun j=>Rep (240*(1330644130+(13*j+12))+87))).card) h1 h2 h3 h4
end OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H3_R1_H4_R1
