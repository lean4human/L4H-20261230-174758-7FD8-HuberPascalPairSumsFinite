import P7FD8.Check

private theorem r_960_961 : checkRange 960 2 = true := by decide +kernel
private theorem r_962_963 : checkRange 962 2 = true := by decide +kernel
private theorem r_964_965 : checkRange 964 2 = true := by decide +kernel
private theorem r_966_967 : checkRange 966 2 = true := by decide +kernel
private theorem r_968_969 : checkRange 968 2 = true := by decide +kernel
private theorem r_970_971 : checkRange 970 2 = true := by decide +kernel
private theorem r_972_973 : checkRange 972 2 = true := by decide +kernel
private theorem r_974_975 : checkRange 974 2 = true := by decide +kernel
private theorem r_976_977 : checkRange 976 2 = true := by decide +kernel
private theorem r_978_979 : checkRange 978 2 = true := by decide +kernel
private theorem r_980_981 : checkRange 980 2 = true := by decide +kernel

theorem slice_S11 (n : Nat) (h1 : 960 ≤ n) (h2 : n < 982) : checkRow n = true :=
  if h : n < 962 then checkRange_sound r_960_961 n (by omega) (by omega)
  else
  if h : n < 964 then checkRange_sound r_962_963 n (by omega) (by omega)
  else
  if h : n < 966 then checkRange_sound r_964_965 n (by omega) (by omega)
  else
  if h : n < 968 then checkRange_sound r_966_967 n (by omega) (by omega)
  else
  if h : n < 970 then checkRange_sound r_968_969 n (by omega) (by omega)
  else
  if h : n < 972 then checkRange_sound r_970_971 n (by omega) (by omega)
  else
  if h : n < 974 then checkRange_sound r_972_973 n (by omega) (by omega)
  else
  if h : n < 976 then checkRange_sound r_974_975 n (by omega) (by omega)
  else
  if h : n < 978 then checkRange_sound r_976_977 n (by omega) (by omega)
  else
  if h : n < 980 then checkRange_sound r_978_979 n (by omega) (by omega)
  else
  checkRange_sound r_980_981 n (by omega) (by omega)
