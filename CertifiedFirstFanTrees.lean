import RelaxedFanConstraints
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 18000
set_option maxHeartbeats 9000000

private def fanTree100:IntervalCertificate:=(.split (.split (.leaf 4 3 5) (.split (.leaf 2 0 5) (.leaf 2 0 5))) (.split (.split (.leaf 2 0 5) (.leaf 2 0 5)) (.split (.leaf 2 0 5) (.leaf 2 0 5))))
private def fanTree101:IntervalCertificate:=(.split (.split (.split (.leaf 2 0 5) (.leaf 2 0 5)) (.split (.leaf 2 0 5) (.leaf 2 0 5))) (.split (.split (.leaf 2 0 5) (.leaf 2 0 5)) (.split (.leaf 2 0 5) (.leaf 2 0 5))))
private def fanTree110:IntervalCertificate:=(.split (.split (.split (.leaf 2 0 5) (.leaf 2 0 5)) (.split (.leaf 2 0 3) (.leaf 2 0 3))) (.split (.leaf 2 0 3) (.leaf 2 0 3)))
private def fanTree111:IntervalCertificate:=(.split (.split (.split (.leaf 2 0 5) (.leaf 2 0 5)) (.split (.leaf 2 0 3) (.leaf 2 0 3))) (.split (.leaf 2 0 3) (.leaf 2 0 3)))
private def fanTree200:IntervalCertificate:=(.split (.split (.leaf 2 0 5) (.split (.leaf 2 0 5) (.leaf 2 0 5))) (.split (.split (.leaf 2 0 5) (.leaf 2 0 5)) (.split (.leaf 2 0 5) (.split (.leaf 2 0 5) (.leaf 2 0 5)))))
private def fanTree201:IntervalCertificate:=(.split (.split (.leaf 2 0 5) (.leaf 2 4 5)) (.split (.split (.leaf 2 0 5) (.leaf 2 0 5)) (.split (.leaf 2 0 5) (.split (.leaf 2 0 5) (.leaf 2 0 5)))))
private def fanTree210:IntervalCertificate:=(.split (.split (.leaf 2 0 5) (.split (.leaf 2 0 3) (.leaf 2 0 3))) (.split (.leaf 2 0 3) (.leaf 2 0 3)))
private def fanTree211:IntervalCertificate:=(.split (.split (.leaf 2 0 5) (.leaf 2 4 5)) (.split (.leaf 2 0 3) (.leaf 2 0 3)))
private def fanTree300:IntervalCertificate:=(.split (.split (.leaf 2 0 5) (.split (.leaf 2 0 5) (.leaf 2 0 5))) (.split (.split (.leaf 2 0 5) (.split (.leaf 2 0 5) (.leaf 2 0 5))) (.split (.split (.leaf 2 0 5) (.leaf 2 0 5)) (.split (.leaf 2 3 5) (.leaf 1 2 3)))))
private def fanTree301:IntervalCertificate:=(.split (.split (.leaf 2 0 5) (.split (.leaf 2 0 5) (.leaf 2 0 5))) (.split (.split (.leaf 2 0 5) (.leaf 2 4 5)) (.split (.split (.leaf 2 0 5) (.leaf 2 0 5)) (.split (.leaf 2 3 5) (.leaf 1 2 3)))))
private def fanTree310:IntervalCertificate:=(.split (.split (.leaf 2 0 5) (.split (.leaf 2 0 5) (.leaf 2 0 3))) (.split (.leaf 2 0 3) (.leaf 2 0 3)))
private def fanTree311:IntervalCertificate:=(.split (.split (.leaf 2 0 5) (.split (.leaf 2 0 5) (.leaf 2 0 3))) (.split (.leaf 2 0 3) (.leaf 2 0 3)))
private def fanTree400:IntervalCertificate:=(.split (.split (.leaf 2 3 5) (.split (.leaf 2 0 5) (.leaf 2 0 5))) (.split (.split (.split (.leaf 2 0 5) (.leaf 2 0 5)) (.split (.leaf 2 0 5) (.split (.leaf 2 0 5) (.leaf 2 0 5)))) (.split (.split (.split (.split (.leaf 2 0 5) (.leaf 2 0 5)) (.split (.leaf 2 0 5) (.split (.leaf 2 0 5) (.leaf 2 0 5)))) (.split (.split (.split (.leaf 2 0 5) (.leaf 2 0 5)) (.split (.split (.leaf 2 0 5) (.leaf 2 0 5)) (.split (.split (.leaf 2 0 5) (.leaf 2 0 5)) (.split (.leaf 2 0 5) (.split (.leaf 2 0 5) (.leaf 2 0 5)))))) (.split (.split (.split (.split (.split (.leaf 2 0 5) (.leaf 2 0 5)) (.split (.leaf 4 0 5) (.leaf 4 0 5))) (.split (.split (.leaf 4 0 5) (.split (.leaf 4 0 5) (.leaf 4 0 5))) (.split (.split (.leaf 4 0 5) (.leaf 4 0 5)) (.split (.leaf 4 0 5) (.leaf 4 0 5))))) (.split (.split (.split (.split (.leaf 4 0 5) (.leaf 4 0 5)) (.leaf 2 3 5)) (.leaf 2 3 5)) (.leaf 2 3 5))) (.split (.leaf 2 3 5) (.leaf 2 3 5))))) (.split (.leaf 2 3 5) (.leaf 1 2 3)))))
private def fanTree401:IntervalCertificate:=(.split (.split (.leaf 2 3 5) (.split (.leaf 2 0 5) (.leaf 2 0 5))) (.split (.split (.split (.leaf 2 0 5) (.leaf 2 0 5)) (.split (.leaf 2 0 5) (.leaf 2 4 5))) (.split (.split (.split (.leaf 2 4 5) (.leaf 2 4 5)) (.split (.split (.leaf 2 4 5) (.leaf 2 4 5)) (.split (.leaf 2 4 5) (.leaf 2 4 5)))) (.split (.leaf 2 3 5) (.leaf 1 2 3)))))
private def fanTree410:IntervalCertificate:=(.split (.split (.split (.leaf 2 0 5) (.leaf 2 0 5)) (.split (.leaf 2 0 5) (.leaf 2 0 3))) (.split (.split (.leaf 2 0 3) (.leaf 2 0 3)) (.leaf 2 0 3)))
private def fanTree411:IntervalCertificate:=(.split (.split (.split (.leaf 2 0 5) (.leaf 2 0 5)) (.split (.leaf 2 0 5) (.leaf 2 0 3))) (.split (.split (.leaf 2 0 3) (.leaf 2 0 3)) (.leaf 2 0 3)))
private def fanTree500:IntervalCertificate:=(.split (.split (.leaf 2 3 5) (.split (.leaf 2 0 5) (.split (.leaf 2 0 5) (.leaf 2 0 5)))) (.split (.split (.split (.leaf 2 0 5) (.split (.leaf 2 0 5) (.leaf 2 0 5))) (.split (.split (.leaf 4 0 5) (.split (.leaf 2 0 5) (.leaf 2 0 5))) (.split (.split (.leaf 4 0 5) (.leaf 4 0 5)) (.leaf 4 0 9)))) (.split (.split (.split (.leaf 4 0 9) (.leaf 4 0 9)) (.split (.leaf 4 0 9) (.leaf 4 0 9))) (.split (.leaf 4 0 9) (.leaf 4 0 9)))))
private def fanTree501:IntervalCertificate:=(.split (.split (.leaf 2 3 5) (.split (.leaf 2 0 5) (.split (.leaf 2 0 5) (.leaf 2 0 5)))) (.split (.split (.split (.leaf 2 0 5) (.leaf 2 4 5)) (.split (.split (.leaf 2 4 5) (.leaf 2 4 5)) (.split (.leaf 2 4 5) (.split (.leaf 2 4 5) (.leaf 2 4 5))))) (.split (.split (.split (.split (.leaf 2 4 5) (.leaf 2 4 5)) (.split (.leaf 2 4 5) (.leaf 2 4 9))) (.split (.split (.leaf 2 4 9) (.leaf 2 4 9)) (.split (.leaf 2 4 9) (.leaf 2 3 9)))) (.split (.leaf 2 3 5) (.leaf 1 2 3)))))
private def fanTree510:IntervalCertificate:=(.split (.split (.split (.leaf 2 0 5) (.leaf 2 0 5)) (.split (.leaf 2 0 5) (.split (.leaf 2 0 5) (.leaf 2 0 3)))) (.split (.split (.leaf 2 0 3) (.leaf 2 0 3)) (.leaf 2 0 3)))
private def fanTree511:IntervalCertificate:=(.split (.split (.split (.leaf 2 0 5) (.leaf 2 0 5)) (.split (.leaf 2 0 5) (.split (.leaf 2 0 5) (.leaf 2 0 3)))) (.split (.split (.leaf 2 0 3) (.leaf 2 0 3)) (.leaf 2 0 3)))
private def fanTree600:IntervalCertificate:=(.split (.split (.leaf 2 3 5) (.split (.leaf 2 0 5) (.split (.leaf 2 0 5) (.leaf 2 0 5)))) (.split (.split (.split (.leaf 2 0 5) (.leaf 2 0 10)) (.split (.leaf 2 0 10) (.leaf 2 0 10))) (.split (.split (.leaf 2 0 10) (.leaf 2 0 10)) (.split (.leaf 2 0 9) (.leaf 2 0 9)))))
private def fanTree601:IntervalCertificate:=(.split (.split (.leaf 2 3 5) (.split (.leaf 2 0 5) (.split (.leaf 2 0 4) (.leaf 2 0 4)))) (.split (.split (.split (.leaf 2 0 4) (.leaf 2 0 4)) (.split (.leaf 2 0 4) (.leaf 2 0 4))) (.split (.split (.leaf 2 0 4) (.leaf 2 0 4)) (.split (.leaf 2 0 4) (.leaf 2 0 4)))))
private def fanTree610:IntervalCertificate:=(.split (.split (.split (.leaf 2 0 5) (.leaf 2 0 5)) (.split (.leaf 2 0 5) (.split (.leaf 2 0 5) (.leaf 2 0 3)))) (.split (.split (.leaf 2 0 3) (.leaf 2 0 3)) (.leaf 2 0 3)))
private def fanTree611:IntervalCertificate:=(.split (.split (.split (.leaf 2 0 5) (.leaf 2 0 5)) (.split (.leaf 2 0 5) (.split (.leaf 2 0 4) (.leaf 2 0 3)))) (.split (.split (.leaf 2 0 3) (.leaf 2 0 3)) (.leaf 2 0 3)))
private def fanTree700:IntervalCertificate:=(.split (.split (.leaf 2 3 5) (.split (.leaf 2 0 5) (.leaf 2 0 5))) (.split (.leaf 2 0 10) (.leaf 2 0 8)))
private def fanTree701:IntervalCertificate:=(.split (.split (.leaf 2 3 5) (.split (.leaf 2 0 4) (.leaf 2 0 4))) (.split (.leaf 2 0 10) (.leaf 2 0 4)))
private def fanTree710:IntervalCertificate:=(.split (.split (.split (.leaf 2 0 5) (.leaf 2 0 5)) (.split (.leaf 2 0 5) (.leaf 2 0 3))) (.split (.leaf 2 0 3) (.leaf 2 0 3)))
private def fanTree711:IntervalCertificate:=(.split (.split (.split (.leaf 2 0 4) (.leaf 2 0 4)) (.split (.leaf 2 0 4) (.leaf 2 0 3))) (.split (.leaf 2 0 3) (.leaf 2 0 3)))
private def fanTree800:IntervalCertificate:=(.split (.split (.leaf 2 0 5) (.leaf 0 1 2)) (.leaf 0 1 2))
private def fanTree801:IntervalCertificate:=(.split (.split (.leaf 2 0 4) (.leaf 0 1 2)) (.leaf 0 1 2))
private def fanTree810:IntervalCertificate:=(.split (.split (.leaf 2 0 3) (.leaf 0 1 2)) (.leaf 0 1 2))
private def fanTree811:IntervalCertificate:=(.split (.split (.leaf 2 0 3) (.leaf 0 1 2)) (.leaf 0 1 2))
def fanTree:ℕ→Bool→Bool→IntervalCertificate
  | 1,false,false=>fanTree100
  | 1,false,true=>fanTree101
  | 1,true,false=>fanTree110
  | 1,true,true=>fanTree111
  | 2,false,false=>fanTree200
  | 2,false,true=>fanTree201
  | 2,true,false=>fanTree210
  | 2,true,true=>fanTree211
  | 3,false,false=>fanTree300
  | 3,false,true=>fanTree301
  | 3,true,false=>fanTree310
  | 3,true,true=>fanTree311
  | 4,false,false=>fanTree400
  | 4,false,true=>fanTree401
  | 4,true,false=>fanTree410
  | 4,true,true=>fanTree411
  | 5,false,false=>fanTree500
  | 5,false,true=>fanTree501
  | 5,true,false=>fanTree510
  | 5,true,true=>fanTree511
  | 6,false,false=>fanTree600
  | 6,false,true=>fanTree601
  | 6,true,false=>fanTree610
  | 6,true,true=>fanTree611
  | 7,false,false=>fanTree700
  | 7,false,true=>fanTree701
  | 7,true,false=>fanTree710
  | 7,true,true=>fanTree711
  | 8,false,false=>fanTree800
  | 8,false,true=>fanTree801
  | 8,true,false=>fanTree810
  | 8,true,true=>fanTree811
  | _,_,_=>.leaf 0 0 0

def selectedFloor:ℚ:=509/4096

theorem check_fan_trees:∀t:Fin 8,∀p s:Bool,(fanTree (t.val+1) p s).check (fanTable selectedFloor (t.val+1) p s) 0 1=true:=by
  decide +kernel
#print axioms check_fan_trees
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
