import PrimitiveHistoryCertificates
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 80000
set_option maxHeartbeats 0
private def w36133e3685:HistoryStep:=(.lin 1 3 9)
theorem checked36133e3685:primitiveCheck 36133 3685 30 w36133e3685=true:=by decide +kernel
private def w51091e5203:HistoryStep:=(.lin 1 3 9)
theorem checked51091e5203:primitiveCheck 51091 5203 31 w51091e5203=true:=by decide +kernel
private def w51217e5201:HistoryStep:=(.advance .emptyL (.advance .emptyL (.advance .emptyL (.advance .emptyL (.advance .emptyL (.advance (.advance .emptyL (.advance .emptyL (.advance .emptyL (.advance .emptyL (.advance (.advance .emptyL (.cut false (.lin 1 0 7) .emptyL)) .emptyR))))) .emptyR))))))
theorem checked51217e5201:primitiveCheck 51217 5201 31 w51217e5201=true:=by decide +kernel
private def w51279e5135:HistoryStep:=(.advance .emptyL (.advance .emptyL (.advance .emptyL (.advance .emptyL (.advance .emptyL (.advance (.advance .emptyL (.advance .emptyL (.advance .emptyL (.advance .emptyL (.advance (.advance .emptyL (.cut false (.lin 0 2 4) .emptyL)) .emptyR))))) .emptyR))))))
theorem checked51279e5135:primitiveCheck 51279 5135 31 w51279e5135=true:=by decide +kernel
private def w51531e5131:HistoryStep:=(.advance .emptyL (.advance .emptyL (.advance .emptyL (.advance .emptyL (.advance .emptyL (.advance (.advance .emptyL (.advance .emptyL (.advance .emptyL (.advance .emptyL (.cut false (.lin 1 0 7) .emptyL))))) .emptyR))))))
theorem checked51531e5131:primitiveCheck 51531 5131 31 w51531e5131=true:=by decide +kernel
private def w72313e7353:HistoryStep:=(.advance .emptyL (.advance .emptyL (.advance .emptyL (.advance .emptyL (.advance .emptyL (.advance (.advance .emptyL (.advance .emptyL (.advance .emptyL (.cut false (.lin 1 0 7) .emptyL)))) .emptyR))))))
theorem checked72313e7353:primitiveCheck 72313 7353 32 w72313e7353=true:=by decide +kernel
private def w72485e7269:HistoryStep:=(.advance .emptyL (.advance .emptyL (.advance .emptyL (.advance .emptyL (.advance .emptyL (.advance (.advance .emptyL (.advance .emptyL (.advance .emptyL (.advance .emptyL (.cut false (.lin 1 0 7) .emptyL))))) .emptyR))))))
theorem checked72485e7269:primitiveCheck 72485 7269 32 w72485e7269=true:=by decide +kernel
private def w72549e7333:HistoryStep:=(.advance .emptyL (.advance .emptyL (.advance .emptyL (.advance .emptyL (.advance .emptyL (.advance (.advance .emptyL (.advance .emptyL (.advance .emptyL (.advance .emptyL (.advance (.advance .emptyL (.advance .emptyL (.advance .emptyL (.advance .emptyL (.advance (.advance .emptyL (.cut false (.lin 1 0 7) .emptyL)) .emptyR))))) .emptyR))))) .emptyR))))))
theorem checked72549e7333:primitiveCheck 72549 7333 32 w72549e7333=true:=by decide +kernel
private def w72611e7267:HistoryStep:=(.advance .emptyL (.advance .emptyL (.advance .emptyL (.advance .emptyL (.advance .emptyL (.advance (.advance .emptyL (.advance .emptyL (.advance .emptyL (.advance .emptyL (.advance (.advance .emptyL (.advance .emptyL (.advance .emptyL (.advance .emptyL (.advance (.advance .emptyL (.cut false (.lin 1 0 7) .emptyL)) .emptyR))))) .emptyR))))) .emptyR))))))
theorem checked72611e7267:primitiveCheck 72611 7267 32 w72611e7267=true:=by decide +kernel
private def w72659e7315:HistoryStep:=(.advance .emptyL (.advance .emptyL (.advance .emptyL (.advance .emptyL (.advance .emptyL (.advance (.advance .emptyL (.advance .emptyL (.advance .emptyL (.cut false (.lin 1 0 7) .emptyL)))) .emptyR))))))
theorem checked72659e7315:primitiveCheck 72659 7315 32 w72659e7315=true:=by decide +kernel
private def w72737e7265:HistoryStep:=(.advance .emptyL (.advance .emptyL (.advance .emptyL (.advance .emptyL (.advance .emptyL (.advance (.advance .emptyL (.advance .emptyL (.advance .emptyL (.advance .emptyL (.cut false (.lin 1 0 7) .emptyL))))) .emptyR))))))
theorem checked72737e7265:primitiveCheck 72737 7265 32 w72737e7265=true:=by decide +kernel
private def w72863e7263:HistoryStep:=(.advance .emptyL (.advance .emptyL (.advance .emptyL (.advance .emptyL (.advance .emptyL (.advance (.advance .emptyL (.advance .emptyL (.advance .emptyL (.advance .emptyL (.cut false (.lin 1 0 7) .emptyL))))) .emptyR))))))
theorem checked72863e7263:primitiveCheck 72863 7263 32 w72863e7263=true:=by decide +kernel
private def w73177e7193:HistoryStep:=(.lin 2 1 7)
theorem checked73177e7193:primitiveCheck 73177 7193 32 w73177e7193=true:=by decide +kernel
def phaseSurvivors:List (ℕ×ℕ×ℕ):=[(36133,3685,30),(51091,5203,31),(51217,5201,31),(51279,5135,31),(51531,5131,31),(72313,7353,32),(72485,7269,32),(72549,7333,32),(72611,7267,32),(72659,7315,32),(72737,7265,32),(72863,7263,32),(73177,7193,32)]
theorem rejected_phase_survivors {b h t r k e:ℕ} {s:Bool} (fl:floorBound (49/400))
    (D:HistoryPacket b h s) (S:PrimitiveScale b h s t r k e) (odd:Odd r)
    (hit:(r,e,k)∈phaseSurvivors):False:=by
  simp only [phaseSurvivors,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hit
  rcases hit with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact rejected_history fl D S odd _ checked36133e3685
  · exact rejected_history fl D S odd _ checked51091e5203
  · exact rejected_history fl D S odd _ checked51217e5201
  · exact rejected_history fl D S odd _ checked51279e5135
  · exact rejected_history fl D S odd _ checked51531e5131
  · exact rejected_history fl D S odd _ checked72313e7353
  · exact rejected_history fl D S odd _ checked72485e7269
  · exact rejected_history fl D S odd _ checked72549e7333
  · exact rejected_history fl D S odd _ checked72611e7267
  · exact rejected_history fl D S odd _ checked72659e7315
  · exact rejected_history fl D S odd _ checked72737e7265
  · exact rejected_history fl D S odd _ checked72863e7263
  · exact rejected_history fl D S odd _ checked73177e7193
#print axioms rejected_phase_survivors
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
