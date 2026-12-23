import sys, os, re

SRC = "product RMT.tex"
OUT = "arxiv/main.tex"

def strip_comments(text):
    out_lines = []
    for raw in text.split("\n"):
        line = raw
        i = 0
        n = len(line)
        res = []
        while i < n:
            ch = line[i]
            if ch == "\\":
                res.append(ch)
                i += 1
                if i < n:
                    res.append(line[i])
                    i += 1
                continue
            if ch == "%":
                break
            res.append(ch)
            i += 1
        out_lines.append("".join(res).rstrip())
    return "\n".join(out_lines)

with open(SRC, "r", encoding="utf-8") as f:
    text = f.read()

print("bytes:", len(text.encode("utf-8")))
print("lines:", text.count("\n") + 1)
print("begin doc:", text.count("\\begin{document}"))
print("end doc:", text.count("\\end{document}"))
print("thebibliography begin:", text.count("\\begin{thebibliography}"))
print("thebibliography end:", text.count("\\end{thebibliography}"))
print("escaped backslash-percent count:", text.count("\\%"))
for m in re.finditer(r"\\(?:url|href)\{[^}]*%[^}]*\}", text):
    print("URL-with-percent:", m.group(0)[:120])

stripped = strip_comments(text)
os.makedirs("arxiv", exist_ok=True)
with open(OUT, "w", encoding="utf-8") as f:
    f.write(stripped)
print("stripped bytes:", len(stripped.encode("utf-8")))
print("stripped lines:", stripped.count("\n") + 1)
print("stripped begin doc:", stripped.count("\\begin{document}"))
print("stripped end doc:", stripped.count("\\end{document}"))
