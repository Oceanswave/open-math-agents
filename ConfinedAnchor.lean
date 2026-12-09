import ConfinedHistoryAngle
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
open MinkowskiLocalSlopes.Mesh
def locusDigits:List Bool:=[false,false,false,false,false,true,false,false,false,false,true,false,false,false,false,true,false,false,false,false,true,false,false,false,false,true,false,false,false,false,true,false,false,false,false,false,true,false,false,false,false,true,false,false,false,false,true,false,false,false,false,true,false,false,false,false,true,false,false,false,false,true,false,false,false,false]
theorem confined_anchor {b h:ℕ} {s:Bool} (fl:floorBound (49/400)) (D:HistoryPacket b h s):
    signedAnchor h s ≡ 4760450081321191489 [ZMOD 147573952589676412928]:=by
  obtain ⟨L,U⟩:=confined_history_angle fl D
  have late:=reversal_frontier_20000000 D.packet.edge
  unfold level at late
  cases s
  · have E:=(complementary b h false).1
    change θ b h true=1-θ b h false at E
    have R:=suffix_of_band (b:=b) (h:=h) (a:=1-locusUpper) (d:=1-locusLower) (locusDigits.map (!·))
      (by change 66 ≤ 5+b;omega) (by push_cast;linarith only [E,U]) (by push_cast;linarith only [E,L]) (by decide +kernel)
    change h%73786976294838206464=71406751254177610719 at R
    change -((2*h+1:ℕ):ℤ)%147573952589676412928=4760450081321191489
    omega
  · have R:=suffix_of_band locusDigits (by change 66 ≤ 5+b;omega) L U (by decide +kernel)
    change h%73786976294838206464=2380225040660595744 at R
    change ((2*h+1:ℕ):ℤ)%147573952589676412928=4760450081321191489
    omega

theorem confined_residual {b h t r k e:ℕ} {s:Bool} (fl:floorBound (49/400)) (D:HistoryPacket b h s)
    (S:PrimitiveScale b h s t r k e):(e:ℤ) ≡ 4760450081321191489*(r:ℤ) [ZMOD 147573952589676412928]:=by
  have late:=reversal_frontier_20000000 D.packet.edge
  have dep:=S.depth
  have dvd:(147573952589676412928:ℤ) ∣ (2:ℤ)^(t+k):=pow_dvd_pow 2 (show 67 ≤ t+k by omega)
  exact (S.code.of_dvd dvd).trans ((confined_anchor fl D).mul_right _)

#print axioms confined_anchor
#print axioms confined_residual
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
