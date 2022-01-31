library(stargazer)

setwd("~/Documents/papers/fixedeffects")
load("LargeDesign.Rdata") 
#load("mediumDesign3.Rdata") # version in paper

MakeTable <- function(MCSubFrame, StatNames, StatLabels = StatNames, dists,alpha) {
  #MCSubFrame <- subset(MCSubFrame, k != 0.25 & n != 200)
  
  if (length(StatNames) != length(StatLabels))
    stop("StatNames and StatLabels must be the same length vectors")

  MCSubFrame$dist <- ifelse(is.na(MCSubFrame$edf), "Exponential", sprintf("$t(%d)$", MCSubFrame$edf))
  
  ## awkard code that generates the latex code for our table.  This
  ## ensures that we have horizontal bars separating the degrees of
  ## freedom, and have the size of each statistic next to eachother.
  SetupTex <- paste("\\begin{tabular}{clr|",
                     paste(rep(paste(rep("r", length(StatNames)), collapse = ""),
                               length(unique(MCSubFrame$dist))), collapse = "|"),
                     "}\n", collapse = "")
  
  ## set up multi-column labels -- list the error degrees of freedom
  LabelTex1 <- paste("\\\\&&&",
                    paste(sprintf("\\multicolumn{%d}{c}{%s}", length(StatNames), dists),
                          collapse = " & "),
                    "\\\\\n")
  ## second row of column labels -- list the statistics
  LabelTex2 <- paste("$n$ & $T$  & $\\alpha$ &",
                     paste(rep(StatLabels, length(dists)), collapse = " & "),
                     "\\\\\n\\hline\\hline")

  sortframe <- expand.grid(StatNames, dists,alpha,stringsAsFactors = FALSE)
  sortframe$o <- seq_along(sortframe$Var1)

  RowTex <- paste(unlist(lapply(split(MCSubFrame, subset(MCSubFrame, select = c(n,s,a))), function(d) {
    mframe <- merge(sortframe, d, by.x = c("Var1", "Var2","Var3"), by.y = c("colnames", "dist","a"))
    sprintf("$%s$ & $%s$ & %s & %s ", d$n[1], d$s[1], d$a[1], 
            paste(round(100 * mframe[order(mframe$o),"r.prob"],2), collapse = " & "))
  })), collapse =  "\\\\\n")

  paste(SetupTex, LabelTex1, LabelTex2, RowTex, "\\\\\\hline\n\\end{tabular}\n")
}

StatNames <-c("Wald.tr.norm", "Wald.ar.norm", "Wald.gr.norm")
StatLabels <-  c("$\\hat G_{tr}$", "$\\hat G_{ar}$", "$\\hat G_{gr}$")
dists <- c("$t(8)$","$t(30)$", "Exponential")
alpha <- c("0","-0.1","0.8")
cat(MakeTable(mc.run, StatNames, StatLabels, dists,alpha), file = "tables/size-table-large1.tex")
