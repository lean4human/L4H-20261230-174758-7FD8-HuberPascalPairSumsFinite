import P7FD8.Check

private theorem r_982_983 : checkRange 982 2 = true := by decide +kernel
private theorem r_984_985 : checkRange 984 2 = true := by decide +kernel
private theorem r_986_987 : checkRange 986 2 = true := by decide +kernel
private theorem r_988_989 : checkRange 988 2 = true := by decide +kernel
private theorem r_990_991 : checkRange 990 2 = true := by decide +kernel
private theorem r_992_993 : checkRange 992 2 = true := by decide +kernel
private theorem r_994_995 : checkRange 994 2 = true := by decide +kernel
private theorem r_996_997 : checkRange 996 2 = true := by decide +kernel
private theorem r_998_999 : checkRange 998 2 = true := by decide +kernel
private theorem r_1000_1000 : checkRange 1000 1 = true := by decide +kernel

theorem slice_S12 (n : Nat) (h1 : 982 ≤ n) (h2 : n < 1001) : checkRow n = true :=
  if h : n < 984 then checkRange_sound r_982_983 n (by omega) (by omega)
  else
  if h : n < 986 then checkRange_sound r_984_985 n (by omega) (by omega)
  else
  if h : n < 988 then checkRange_sound r_986_987 n (by omega) (by omega)
  else
  if h : n < 990 then checkRange_sound r_988_989 n (by omega) (by omega)
  else
  if h : n < 992 then checkRange_sound r_990_991 n (by omega) (by omega)
  else
  if h : n < 994 then checkRange_sound r_992_993 n (by omega) (by omega)
  else
  if h : n < 996 then checkRange_sound r_994_995 n (by omega) (by omega)
  else
  if h : n < 998 then checkRange_sound r_996_997 n (by omega) (by omega)
  else
  if h : n < 1000 then checkRange_sound r_998_999 n (by omega) (by omega)
  else
  checkRange_sound r_1000_1000 n (by omega) (by omega)
