#include "clause.h"
typedef struct {
          int       number;
        }
          yystype;
# define YYSTYPE yystype
           static const unsigned char yystos = {
               0,    13,    24,    17,     0,     3,     4,     5,     6,     7,        8,     9,    10,    11,    12,    14,    15,    16,    26,    31,       32,    33,    34,    17,    18,    17,    17,    17,    17,    26,       21,    37,    26,    25,    26,    21,    21,    25,    19,    22,       34,    38,    18,    18,    18,    19,    27,    29,    19,    18,       22,    15,    26,    26,    34,    35,    36,    35,    34,    19,       19,    17,    18,    28,    30,    20,    34,    36,    22,    22,       19,    18,    18,    26,    26,    19,    19 };
# define YYPARSE_PARAM_DECL
  void  yyparse ()      YYPARSE_PARAM_DECL {
                    register YYSTYPE *yyvsp;
          YYSTYPE yyval;
          int yylen;
           yyvsp -= yylen;
          *++yyvsp = yyval;
       	   for (;
       ;
       )     {             YYDSYMPRINT ((stderr, 		    yystos, *yyvsp));             yyvsp--;           }
        }
