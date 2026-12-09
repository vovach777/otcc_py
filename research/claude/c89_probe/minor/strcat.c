char *t = "ab" "cd"
          "ef";
int main(){ char k[] = "x" "y"; printf("%s %s %d %s\n", t, k, (int)sizeof(k), "1""2""3"); printf("%c%c\n", "AB" "CD"[2], *("p" "q" + 1)); return 0; }
