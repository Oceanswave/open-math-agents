import AncestorLinearCuts
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 30000
set_option maxHeartbeats 20000000
def ancestorFloor:ℚ:=21/170
def ancestorTable (t:ℕ) (p s:Bool) (lo hi:ℚ):List Inequality:=
  fanTable ancestorFloor t p s lo hi ++ pastCuts ancestorFloor lo hi 16 ⟨1,-1,-1⟩ ⟨0,1,1⟩
private def orderedTree100:IntervalCertificate:=(.split (.split (.leaf 4 3 5) (.split (.leaf 2 0 5) (.leaf 2 0 5))) (.split (.split (.leaf 2 0 5) (.leaf 2 0 5)) (.split (.leaf 2 0 5) (.leaf 2 0 5))))
private def orderedTree101:IntervalCertificate:=(.split (.split (.split (.leaf 2 0 5) (.leaf 2 0 5)) (.split (.leaf 2 0 5) (.leaf 2 0 5))) (.split (.split (.leaf 2 0 5) (.leaf 2 0 5)) (.split (.leaf 2 0 5) (.leaf 2 0 5))))
private def orderedTree110:IntervalCertificate:=(.split (.split (.split (.leaf 2 0 5) (.leaf 2 0 5)) (.split (.leaf 2 0 3) (.leaf 2 0 3))) (.split (.leaf 2 0 3) (.leaf 2 0 3)))
private def orderedTree111:IntervalCertificate:=(.split (.split (.split (.leaf 2 0 5) (.leaf 2 0 5)) (.split (.leaf 2 0 3) (.leaf 2 0 3))) (.split (.leaf 2 0 3) (.leaf 2 0 3)))
private def orderedTree200:IntervalCertificate:=(.split (.split (.leaf 2 0 5) (.split (.leaf 2 0 5) (.leaf 2 0 5))) (.split (.split (.leaf 2 0 5) (.leaf 2 0 5)) (.split (.leaf 2 0 5) (.split (.leaf 2 0 5) (.leaf 2 0 5)))))
private def orderedTree201:IntervalCertificate:=(.split (.split (.leaf 2 0 5) (.leaf 2 4 5)) (.split (.split (.leaf 2 0 5) (.leaf 2 0 5)) (.split (.leaf 2 0 5) (.split (.leaf 2 0 5) (.leaf 2 0 5)))))
private def orderedTree210:IntervalCertificate:=(.split (.split (.leaf 2 0 5) (.split (.leaf 2 0 3) (.leaf 2 0 3))) (.split (.leaf 2 0 3) (.leaf 2 0 3)))
private def orderedTree211:IntervalCertificate:=(.split (.split (.leaf 2 0 5) (.leaf 2 4 5)) (.split (.leaf 2 0 3) (.leaf 2 0 3)))
private def orderedTree300:IntervalCertificate:=(.split (.split (.leaf 2 0 5) (.split (.leaf 2 0 5) (.leaf 2 0 5))) (.split (.split (.leaf 2 0 5) (.split (.leaf 2 0 5) (.leaf 2 0 5))) (.split (.split (.leaf 2 0 5) (.leaf 2 0 5)) (.split (.leaf 2 3 5) (.leaf 1 2 3)))))
private def orderedTree301:IntervalCertificate:=(.split (.split (.leaf 2 0 5) (.split (.leaf 2 0 5) (.leaf 2 0 5))) (.split (.split (.leaf 2 0 5) (.leaf 2 4 5)) (.split (.split (.leaf 2 0 5) (.leaf 2 0 5)) (.split (.leaf 2 3 5) (.leaf 1 2 3)))))
private def orderedTree310:IntervalCertificate:=(.split (.split (.leaf 2 0 5) (.split (.leaf 2 0 5) (.leaf 2 0 3))) (.split (.leaf 2 0 3) (.leaf 2 0 3)))
private def orderedTree311:IntervalCertificate:=(.split (.split (.leaf 2 0 5) (.split (.leaf 2 0 5) (.leaf 2 0 3))) (.split (.leaf 2 0 3) (.leaf 2 0 3)))
private def orderedTree400:IntervalCertificate:=(.split (.split (.leaf 2 3 5) (.split (.leaf 2 0 5) (.leaf 2 0 5))) (.split (.split (.split (.leaf 2 0 5) (.leaf 2 0 5)) (.split (.leaf 2 0 5) (.split (.leaf 2 0 5) (.leaf 2 0 5)))) (.split (.split (.split (.split (.leaf 2 0 5) (.leaf 2 0 5)) (.split (.leaf 2 0 5) (.split (.leaf 2 0 5) (.leaf 2 0 5)))) (.split (.split (.split (.leaf 2 0 12) (.split (.leaf 2 0 5) (.leaf 2 0 5))) (.split (.split (.split (.leaf 2 0 5) (.leaf 2 0 5)) (.split (.split (.leaf 2 0 5) (.leaf 2 0 5)) (.leaf 2 0 13))) (.split (.leaf 2 0 13) (.leaf 2 0 13)))) (.split (.split (.split (.split (.leaf 2 0 13) (.split (.leaf 2 0 13) (.leaf 2 0 13))) (.split (.split (.leaf 2 0 14) (.leaf 2 0 14)) (.split (.split (.leaf 2 0 14) (.leaf 2 0 14)) (.split (.leaf 2 0 15) (.leaf 2 0 15))))) (.split (.split (.split (.split (.split (.leaf 2 0 15) (.split (.leaf 2 0 15) (.leaf 2 0 16))) (.split (.leaf 2 0 16) (.leaf 2 0 16))) (.split (.split (.split (.leaf 2 0 16) (.split (.leaf 2 0 16) (.leaf 2 0 16))) (.split (.split (.split (.leaf 2 0 16) (.leaf 2 3 5)) (.leaf 2 3 5)) (.leaf 2 3 5))) (.split (.leaf 2 3 5) (.leaf 2 3 5)))) (.split (.leaf 2 3 5) (.leaf 2 3 5))) (.leaf 2 3 5))) (.split (.leaf 2 3 5) (.leaf 2 3 5))))) (.split (.leaf 2 3 5) (.leaf 1 2 3)))))
private def orderedTree401:IntervalCertificate:=(.split (.split (.leaf 2 3 5) (.split (.leaf 2 0 5) (.leaf 2 0 5))) (.split (.split (.split (.leaf 2 0 5) (.leaf 2 0 5)) (.split (.leaf 2 0 5) (.leaf 2 4 5))) (.split (.split (.split (.leaf 2 4 5) (.leaf 2 4 5)) (.split (.split (.leaf 2 4 5) (.leaf 2 4 5)) (.split (.leaf 2 4 5) (.leaf 2 4 5)))) (.split (.leaf 2 3 5) (.leaf 1 2 3)))))
private def orderedTree410:IntervalCertificate:=(.split (.split (.split (.leaf 2 0 5) (.leaf 2 0 5)) (.split (.leaf 2 0 5) (.leaf 2 0 5))) (.split (.split (.leaf 2 0 3) (.leaf 2 0 3)) (.leaf 2 0 3)))
private def orderedTree411:IntervalCertificate:=(.split (.split (.split (.leaf 2 0 5) (.leaf 2 0 5)) (.split (.leaf 2 0 5) (.leaf 2 0 5))) (.split (.split (.leaf 2 0 3) (.leaf 2 0 3)) (.leaf 2 0 3)))
private def orderedTree500:IntervalCertificate:=(.split (.split (.leaf 2 3 5) (.split (.leaf 2 0 5) (.split (.leaf 2 0 5) (.leaf 2 0 5)))) (.split (.split (.split (.leaf 2 0 5) (.leaf 2 0 10)) (.split (.split (.leaf 2 0 10) (.leaf 2 0 10)) (.split (.leaf 2 0 11) (.split (.leaf 2 0 11) (.leaf 2 0 11))))) (.split (.split (.split (.split (.leaf 2 0 12) (.leaf 2 0 12)) (.leaf 4 0 9)) (.split (.leaf 4 0 9) (.leaf 4 0 9))) (.split (.leaf 2 3 5) (.leaf 4 0 9)))))
private def orderedTree501:IntervalCertificate:=(.split (.split (.leaf 2 3 5) (.split (.leaf 2 0 5) (.split (.leaf 2 0 5) (.leaf 2 0 5)))) (.split (.split (.split (.leaf 2 0 5) (.leaf 2 0 10)) (.split (.split (.leaf 2 0 10) (.leaf 2 0 10)) (.split (.leaf 2 0 11) (.split (.leaf 2 0 11) (.leaf 2 0 11))))) (.split (.split (.split (.split (.leaf 2 0 12) (.leaf 2 0 12)) (.split (.leaf 2 4 9) (.leaf 2 4 9))) (.split (.split (.leaf 2 4 9) (.leaf 2 4 9)) (.split (.leaf 2 4 9) (.leaf 2 3 9)))) (.split (.leaf 2 3 5) (.leaf 1 2 3)))))
private def orderedTree510:IntervalCertificate:=(.split (.split (.split (.leaf 2 0 5) (.leaf 2 0 5)) (.split (.leaf 2 0 5) (.split (.leaf 2 0 5) (.leaf 2 0 3)))) (.split (.split (.leaf 2 0 3) (.leaf 2 0 3)) (.leaf 2 0 3)))
private def orderedTree511:IntervalCertificate:=(.split (.split (.split (.leaf 2 0 5) (.leaf 2 0 5)) (.split (.leaf 2 0 5) (.split (.leaf 2 0 5) (.leaf 2 0 3)))) (.split (.split (.leaf 2 0 3) (.leaf 2 0 3)) (.leaf 2 0 3)))
private def orderedTree600:IntervalCertificate:=(.split (.split (.leaf 2 3 5) (.split (.leaf 2 0 5) (.split (.leaf 2 0 5) (.leaf 2 0 5)))) (.split (.split (.split (.leaf 2 0 10) (.leaf 2 0 10)) (.split (.leaf 2 0 10) (.leaf 2 0 10))) (.split (.split (.leaf 2 0 10) (.leaf 2 0 10)) (.split (.leaf 2 0 10) (.leaf 2 0 9)))))
private def orderedTree601:IntervalCertificate:=(.split (.split (.leaf 2 3 5) (.split (.leaf 2 0 5) (.split (.leaf 2 0 4) (.leaf 2 0 4)))) (.split (.split (.split (.leaf 2 0 4) (.leaf 2 0 4)) (.split (.leaf 2 0 4) (.leaf 2 0 4))) (.split (.split (.leaf 2 0 4) (.leaf 2 0 4)) (.split (.leaf 2 0 4) (.leaf 2 0 4)))))
private def orderedTree610:IntervalCertificate:=(.split (.split (.split (.leaf 2 0 5) (.leaf 2 0 5)) (.split (.leaf 2 0 5) (.split (.leaf 2 0 5) (.leaf 2 0 3)))) (.split (.split (.leaf 2 0 3) (.leaf 2 0 3)) (.leaf 2 0 3)))
private def orderedTree611:IntervalCertificate:=(.split (.split (.split (.leaf 2 0 5) (.leaf 2 0 5)) (.split (.leaf 2 0 5) (.split (.leaf 2 0 4) (.leaf 2 0 3)))) (.split (.split (.leaf 2 0 3) (.leaf 2 0 3)) (.leaf 2 0 3)))
private def orderedTree700:IntervalCertificate:=(.split (.split (.leaf 2 3 5) (.split (.leaf 2 0 5) (.leaf 2 0 5))) (.split (.split (.leaf 2 0 5) (.leaf 2 0 5)) (.leaf 2 0 9)))
private def orderedTree701:IntervalCertificate:=(.split (.split (.leaf 2 3 5) (.split (.leaf 2 0 4) (.leaf 2 0 4))) (.split (.split (.leaf 2 0 4) (.leaf 2 0 4)) (.leaf 2 0 4)))
private def orderedTree710:IntervalCertificate:=(.split (.split (.split (.leaf 2 0 5) (.leaf 2 0 5)) (.split (.leaf 2 0 5) (.leaf 2 0 3))) (.split (.split (.leaf 2 0 3) (.leaf 2 0 3)) (.leaf 2 0 3)))
private def orderedTree711:IntervalCertificate:=(.split (.split (.split (.leaf 2 0 4) (.leaf 2 0 4)) (.split (.leaf 2 0 4) (.leaf 2 0 3))) (.split (.split (.leaf 2 0 3) (.leaf 2 0 3)) (.leaf 2 0 3)))
private def orderedTree800:IntervalCertificate:=(.split (.split (.leaf 2 0 5) (.leaf 0 1 2)) (.leaf 0 1 2))
private def orderedTree801:IntervalCertificate:=(.split (.split (.leaf 2 0 4) (.leaf 0 1 2)) (.leaf 0 1 2))
private def orderedTree810:IntervalCertificate:=(.split (.split (.leaf 2 0 3) (.leaf 0 1 2)) (.leaf 0 1 2))
private def orderedTree811:IntervalCertificate:=(.split (.split (.leaf 2 0 3) (.leaf 0 1 2)) (.leaf 0 1 2))
def orderedTree:ℕ→Bool→Bool→IntervalCertificate
  | 1,false,false=>orderedTree100
  | 1,false,true=>orderedTree101
  | 1,true,false=>orderedTree110
  | 1,true,true=>orderedTree111
  | 2,false,false=>orderedTree200
  | 2,false,true=>orderedTree201
  | 2,true,false=>orderedTree210
  | 2,true,true=>orderedTree211
  | 3,false,false=>orderedTree300
  | 3,false,true=>orderedTree301
  | 3,true,false=>orderedTree310
  | 3,true,true=>orderedTree311
  | 4,false,false=>orderedTree400
  | 4,false,true=>orderedTree401
  | 4,true,false=>orderedTree410
  | 4,true,true=>orderedTree411
  | 5,false,false=>orderedTree500
  | 5,false,true=>orderedTree501
  | 5,true,false=>orderedTree510
  | 5,true,true=>orderedTree511
  | 6,false,false=>orderedTree600
  | 6,false,true=>orderedTree601
  | 6,true,false=>orderedTree610
  | 6,true,true=>orderedTree611
  | 7,false,false=>orderedTree700
  | 7,false,true=>orderedTree701
  | 7,true,false=>orderedTree710
  | 7,true,true=>orderedTree711
  | 8,false,false=>orderedTree800
  | 8,false,true=>orderedTree801
  | 8,true,false=>orderedTree810
  | 8,true,true=>orderedTree811
  | _,_,_=>.leaf 0 0 0
theorem ordered_trees_checked : ∀t:Fin 8,∀p s:Bool,
    (orderedTree (t.val+1) p s).check (ancestorTable (t.val+1) p s) 0 1=true:= by decide +kernel
#print axioms ordered_trees_checked
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
