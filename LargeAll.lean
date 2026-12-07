import CoreEnumeration
import TinyBlock0
import TinyBlock1
import TinyBlock2
import TinyBlock3
import TinyBlock4
import TinyBlock5
import TinyBlock6
import TinyBlock7
import TinyBlock8
import TinyBlock9
import TinyBlock10
import TinyBlock11
import TinyBlock12
import TinyBlock13
import TinyBlock14
import TinyBlock15
import TinyBlock16
import TinyBlock17
import TinyBlock18
import TinyBlock19
import TinyBlock20
import TinyBlock21
import TinyBlock22
import TinyBlock23
import TinyBlock24
import TinyBlock25
import TinyBlock26
import TinyBlock27
import TinyBlock28
import TinyBlock29
import TinyBlock30
import TinyBlock31
import TinyBlock32
import TinyBlock33
import TinyBlock34
import TinyBlock35
import TinyBlock36
import TinyBlock37
import TinyBlock38
import TinyBlock39
namespace PowerfulEuclid.Three
def tested := (((((vals0++vals1)++(vals2++(vals3++vals4)))++((vals5++vals6)++(vals7++(vals8++vals9))))++(((vals10++vals11)++(vals12++(vals13++vals14)))++((vals15++vals16)++(vals17++(vals18++vals19)))))++((((vals20++vals21)++(vals22++(vals23++vals24)))++((vals25++vals26)++(vals27++(vals28++vals29))))++(((vals30++vals31)++(vals32++(vals33++vals34)))++((vals35++vals36)++(vals37++(vals38++vals39))))))
private theorem known : ∀ d∈tested,ExcludesDivisor d := (append_table (append_table (append_table (append_table (append_table all0 all1) (append_table all2 (append_table all3 all4))) (append_table (append_table all5 all6) (append_table all7 (append_table all8 all9)))) (append_table (append_table (append_table all10 all11) (append_table all12 (append_table all13 all14))) (append_table (append_table all15 all16) (append_table all17 (append_table all18 all19))))) (append_table (append_table (append_table (append_table all20 all21) (append_table all22 (append_table all23 all24))) (append_table (append_table all25 all26) (append_table all27 (append_table all28 all29)))) (append_table (append_table (append_table all30 all31) (append_table all32 (append_table all33 all34))) (append_table (append_table all35 all36) (append_table all37 (append_table all38 all39))))))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
def table_eq : PowerfulEuclid.Four.large=tested := by decide +kernel
theorem large_core {a b c : ℕ} (ha : Five.Good a) (hb : Five.Good b) (hc : Five.Good c)
    (ab : a<b) (bc : b<c) (small : c≤6569) (cap : a*b*c*c≤30071232849)
    (big : 2*1325648472^2<(a*b*c)^3) : ExcludesDivisor (a*b*c) :=
  known _ (table_eq ▸ Four.enumerated ha hb hc ab bc small cap big)
end PowerfulEuclid.Three
