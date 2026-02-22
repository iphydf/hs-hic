typedef struct Entry Entry;

struct Entry {
    uint32_t key;
    uint8_t *_Nullable data;
    Entry *_Nullable next;
};

typedef struct Table {
    Entry *_Nullable lists[4];
    uint32_t current;
} Table;

bool table_add(Table *_Nonnull table, uint32_t key)
{
    Entry *entry = (Entry *)calloc(1, sizeof(Entry));
    if (entry == nullptr) {
        return false;
    }
    entry->key = key;
    entry->data = (uint8_t *)malloc(4);
    entry->next = table->lists[0];
    table->lists[0] = entry;
    return true;
}

void table_pop(Table *_Nonnull table)
{
    Entry *entry = table->lists[0];
    if (entry != nullptr) {
        table->lists[0] = entry->next;
        free(entry->data);
        free(entry);
    }
}

static void table_next(Table *_Nonnull table)
{
    table->current = 1;
}

void table_replace(Table *_Nonnull table) // error: table->lists[table->current] may point to a freed node of the list of Entry
{
    table->current = 0;
    Entry *entry = table->lists[table->current];
    if (entry == nullptr) {
        return;
    }
    Entry *next = entry->next;
    free(entry->data);
    free(entry);
    table_next(table);
    table->lists[table->current] = next;
}
