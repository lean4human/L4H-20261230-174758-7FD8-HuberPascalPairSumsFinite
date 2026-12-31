import P7FD8.Check

private theorem r_930_931 : checkRange 930 2 = true := by decide +kernel
private theorem r_932_933 : checkRange 932 2 = true := by decide +kernel
private theorem r_934_935 : checkRange 934 2 = true := by decide +kernel
private theorem r_936_937 : checkRange 936 2 = true := by decide +kernel
private theorem r_938_939 : checkRange 938 2 = true := by decide +kernel
private theorem r_940_941 : checkRange 940 2 = true := by decide +kernel
private theorem r_942_943 : checkRange 942 2 = true := by decide +kernel
private theorem r_944_945 : checkRange 944 2 = true := by decide +kernel
private theorem r_946_947 : checkRange 946 2 = true := by decide +kernel
private theorem r_948_949 : checkRange 948 2 = true := by decide +kernel
private theorem r_950_951 : checkRange 950 2 = true := by decide +kernel
private theorem r_952_953 : checkRange 952 2 = true := by decide +kernel
private theorem r_954_955 : checkRange 954 2 = true := by decide +kernel
private theorem r_956_957 : checkRange 956 2 = true := by decide +kernel
private theorem r_958_959 : checkRange 958 2 = true := by decide +kernel

theorem slice_S10 (n : Nat) (h1 : 930 ≤ n) (h2 : n < 960) : checkRow n = true :=
  if h : n < 932 then checkRange_sound r_930_931 n (by omega) (by omega)
  else
  if h : n < 934 then checkRange_sound r_932_933 n (by omega) (by omega)
  else
  if h : n < 936 then checkRange_sound r_934_935 n (by omega) (by omega)
  else
  if h : n < 938 then checkRange_sound r_936_937 n (by omega) (by omega)
  else
  if h : n < 940 then checkRange_sound r_938_939 n (by omega) (by omega)
  else
  if h : n < 942 then checkRange_sound r_940_941 n (by omega) (by omega)
  else
  if h : n < 944 then checkRange_sound r_942_943 n (by omega) (by omega)
  else
  if h : n < 946 then checkRange_sound r_944_945 n (by omega) (by omega)
  else
  if h : n < 948 then checkRange_sound r_946_947 n (by omega) (by omega)
  else
  if h : n < 950 then checkRange_sound r_948_949 n (by omega) (by omega)
  else
  if h : n < 952 then checkRange_sound r_950_951 n (by omega) (by omega)
  else
  if h : n < 954 then checkRange_sound r_952_953 n (by omega) (by omega)
  else
  if h : n < 956 then checkRange_sound r_954_955 n (by omega) (by omega)
  else
  if h : n < 958 then checkRange_sound r_956_957 n (by omega) (by omega)
  else
  checkRange_sound r_958_959 n (by omega) (by omega)
